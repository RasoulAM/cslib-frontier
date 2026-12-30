/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnceComposition.Defs
import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Internal
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Per-party write-once monotonicity, coin exposure, and isolation under `composeAdaptive`

Proves that composing `DistributedHybridProtocol.toWriteOnceAdaptiveHybrid` with a subroutine `σ`
via `composeAdaptive` omits global `recordSnapshot` histories (`CorruptionReport.history = none`),
records each party's initialization coins and per-activation outer coins without leaking other
parties' activations or `.net` calls, and preserves append-only `WriteOnceState.TapePrefix`
monotonicity and `PartyInitRecord` immutability. When `σ = P.toWriteOnceAdaptive memσ`, own-party
subroutine routing (`liftOwnParty`) extends these invariants to the subroutine state and the entire
composed `CorruptionReport`.

## Scope

Original library infrastructure in the statistical, call-bounded, fixed-`n`-party,
single-subroutine, pull-only adaptive port model — **not** the PPT interactive Turing machine model
of [Canetti2020] §7.1.1. Shared `NetState` is not isolated across handlers, and both honest and
adversary-driven corrupted-party inputs append to `tapes i`.

## Main results

* `Cslib.Crypto.Protocols.UC.mem_support_adaptiveRouter_compose_toWriteOnce_init`,
  `Cslib.Crypto.Protocols.UC.mem_support_compose_toWriteOnce_handle_input`,
  `Cslib.Crypto.Protocols.UC.mem_support_compose_toWriteOnce_handle_net`,
  `Cslib.Crypto.Protocols.UC.adaptiveRouter_compose_toWriteOnce_monotone`,
  `Cslib.Crypto.Protocols.UC.adaptiveRouter_compose_toWriteOnce_outer_party_eq`,
  `Cslib.Crypto.Protocols.UC.adaptiveRouter_compose_toWriteOnce_dist_monotone`,
  `Cslib.Crypto.Protocols.UC.adaptiveRouter_compose_toWriteOnce_dist_party_eq`: initial-state
  coin-record characterization, single-step coin exposure and `.net` invariance, append-only
  `TapePrefix` monotonicity, `initRecord` immutability, and per-party `CorruptionReport`
  non-leakage across `composeAdaptive`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020
  (ePrint 2000/067 of Feb 11, 2020): Section 7.1.1 (p. 28:71), background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Machine (closeEval mem_support_closeEval_pure mem_support_closeEval_bind)
open AdaptiveCompositionInternal (composeInit composeRouterInit adaptiveRouter_composeAdaptive_init)

/-! ### Write-once monotonicity, coin exposure, and isolation across `composeAdaptive` -/

section Isolation

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR Viewσ : Type}

private theorem adaptiveRouter_runFrom_inv {View α : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n))
    (Inv : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ → Prop)
    (R : (P.machine κ).State → Finset (Fin n) → (P.machine κ).State → Finset (Fin n) → Prop)
    (hrefl : ∀ s C, R s C s C)
    (htrans : ∀ {s₁ C₁ s₂ C₂ s₃ C₃}, R s₁ C₁ s₂ C₂ → R s₂ C₂ s₃ C₃ → R s₁ C₁ s₃ C₃)
    (hIn : ∀ i x s C out s',
      ((i ∉ C ∧ Inv (.inl (.party i x))) ∨ (i ∈ C ∧ Inv (.inr (.party i x)))) →
      (out, s') ∈ (closeEval (((P.machine κ).handle (.inl (i, x))).run s)).support → R s C s' C)
    (hNet : ∀ nq s C r s',
      (r, s') ∈ (closeEval (((P.machine κ).handle (.inr nq)).run s)).support → R s C s' C)
    (hCor : ∀ i s C, i ∉ C → Inv (.inr (.corrupt i)) → R s C (P.onCorrupt κ i s) (insert i C))
    (prog : ProbOracleComp (adaptiveProtocolSpec n In Out NetQ NetR View) α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Inv) prog)
    (rs : AdaptiveRouterState (P.machine κ).State View n)
    {a : α} {rs' : AdaptiveRouterState (P.machine κ).State View n}
    (hx : (a, rs') ∈ (closeEval ((adaptiveRouter mode P κ C₀).runFrom prog rs)).support) :
    R rs.inner rs.corrupted rs'.inner rs'.corrupted := by
  refine Machine.mem_support_closeEval_runFrom_invariant (adaptiveRouter mode P κ C₀) Inv
    (fun s₁ s₂ => R s₁.inner s₁.corrupted s₂.inner s₂.corrupted)
    (fun s => hrefl s.inner s.corrupted) (fun h₁ h₂ => htrans h₁ h₂) prog hprog rs hx
    fun q st {y} hq hy => ?_
  dsimp only [adaptiveRouter, StateT.run] at hy
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy
    · exact (mem_support_closeEval_pure.mp hy) ▸ hrefl _ _
    · obtain ⟨⟨out, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
      exact (mem_support_closeEval_pure.mp hy') ▸ hIn i x _ _ out s' (.inl ⟨hi, hq⟩) hs'
  · exact (mem_support_closeEval_pure.mp hy) ▸ hrefl _ _
  · by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy
    · obtain ⟨⟨out, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
      exact (mem_support_closeEval_pure.mp hy') ▸ hIn i x _ _ out s' (.inr ⟨hi, hq⟩) hs'
    · exact (mem_support_closeEval_pure.mp hy) ▸ hrefl _ _
  · cases mode
    · by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy <;>
        exact (mem_support_closeEval_pure.mp hy) ▸ hrefl _ _
    · obtain rfl := mem_support_closeEval_pure.mp hy
      by_cases hi : i ∈ st.corrupted <;> simp only [hi, ↓reduceIte]
      · exact hrefl _ _
      · exact hCor i _ _ hi hq
  · obtain ⟨⟨r, s'⟩, hs', hy'⟩ := mem_support_closeEval_bind.mp hy
    exact (mem_support_closeEval_pure.mp hy') ▸ hNet nq _ _ r s' hs'

private theorem update_initRecord_eq {PartyState : Type}
    (parties : Fin n → InitLoggedState PartyState) (i j : Fin n) (st' : PartyState) :
    (Function.update parties i { parties i with state := st' } j).initRecord =
      (parties j).initRecord := by
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

variable (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)

/-- The composed router's `CorruptionReport.history` is always `none`. -/
@[simp] theorem composeAdaptive_toWriteOnce_history (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ) (κ : ℕ) (i : Fin n)
    (rs : CompWriteOnceRouterState ρ mem σ κ) :
    ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).corruptionReport κ i rs).history =
      none := rfl

/-- The outer protocol's `CorruptionReport.history` inside `composeAdaptive` is always `none`. -/
@[simp] theorem composeAdaptive_toWriteOnce_outer_history (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ) (κ : ℕ) (i : Fin n)
    (rs : CompWriteOnceRouterState ρ mem σ κ) :
    ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).corruptionReport κ i
      rs).current.outer.history = none := rfl

/-- The outer `current` view of `composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ` exposes only
party `i`'s current outer state and, iff `mem = .nonErasing`, its `initRecord` and `tape`. -/
@[simp] theorem composeAdaptive_toWriteOnce_outer_current (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ) (κ : ℕ) (i : Fin n)
    (rs : CompWriteOnceRouterState ρ mem σ κ) :
    ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).corruptionReport κ i
        rs).current.outer.current =
      { current := (rs.inner.outer.inner.inner.parties i).state
        initRecord :=
          if mem = .nonErasing then some (rs.inner.outer.inner.inner.parties i).initRecord
          else none
        tape := if mem = .nonErasing then some (rs.inner.outer.inner.tapes i) else none } := rfl

/-- For a write-once distributed subroutine `P.toWriteOnceAdaptive memσ`, the subroutine's
`CorruptionReport.history` inside `composeAdaptive` is also `none`. -/
@[simp] theorem composeAdaptive_toWriteOnce_sub_history (memρ memσ : PartyMemory)
    (P : DistributedProtocol n SubIn SubOut NQ NR) (κ : ℕ) (i : Fin n)
    (rs : CompWriteOnceRouterState ρ memρ (P.toWriteOnceAdaptive memσ) κ) :
    ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ)
      (P.toWriteOnceAdaptive memσ)).corruptionReport κ i rs).current.sub.history = none := rfl

/-- Every supported initial state of
`adaptiveRouter mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) κ C₀` synchronizes all
three corrupted sets to `C₀`, starts with empty outer tapes, and records each party `i`'s
pre-corruption `(initState, initCoins)` from `recordInitCoins (ρ.initParty κ i)`. -/
theorem mem_support_adaptiveRouter_compose_toWriteOnce_init
    (mode : CorruptionMode) (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ) (κ : ℕ) (C₀ : Finset (Fin n))
    {rs : CompWriteOnceRouterState ρ mem σ κ}
    (hrs : rs ∈ (ProbComp.eval (adaptiveRouter mode
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) κ C₀).init).support) :
    rs.corrupted = C₀ ∧ rs.inner.outer.corrupted = C₀ ∧ rs.inner.sub.corrupted = C₀ ∧
      rs.inner.outer.inner.tapes = (fun _ => []) ∧
      (∀ i, let rec_ := (rs.inner.outer.inner.inner.parties i).initRecord
        (rec_.initState, rec_.initCoins) ∈
          (ProbComp.eval (recordInitCoins (ρ.initParty κ i))).support ∧
        (i ∉ C₀ → (rs.inner.outer.inner.inner.parties i).state = rec_.initState)) ∧
      ∃ sσ ∈ (ProbComp.eval (σ.machine κ).init).support,
        rs.inner.sub.inner = σ.applyInitialCorruptions κ C₀ sσ := by
  rw [adaptiveRouter_composeAdaptive_init, ProbComp.eval_bind] at hrs
  obtain ⟨sσ, hsσ, hrs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrs
  rw [ProbComp.eval_bind] at hrs
  obtain ⟨sρ, hsρ, hrs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrs
  have hpure : rs ∈ (PMF.pure
      (composeRouterInit (ρ.toWriteOnceAdaptiveHybrid mem) σ κ C₀ sρ sσ)).support :=
    (ProbComp.eval_pure (composeRouterInit (ρ.toWriteOnceAdaptiveHybrid mem) σ κ C₀ sρ sσ)) ▸ hrs
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hpure
  obtain ⟨hparties, _, htapes⟩ := (ρ.mem_support_toWriteOnce_init_iff mem κ sρ).mp hsρ
  let step : DistributedState n (InitLoggedState ρ.PartyState) ρ.NetState → Fin n →
      DistributedState n (InitLoggedState ρ.PartyState) ρ.NetState :=
    fun acc i => if i ∈ C₀ then (ρ.withInitRecord.toAdaptiveHybrid .erasing).onCorrupt κ i acc
      else acc
  have hfold : ∀ (l : List (Fin n)) acc,
      (∀ j, ((l.foldl step acc).parties j).initRecord = (acc.parties j).initRecord) ∧
        (∀ j, j ∉ C₀ → (l.foldl step acc).parties j = acc.parties j) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
    | cons i rest ih =>
      intro acc
      obtain ⟨hr, hp⟩ := ih (step acc i)
      refine ⟨fun j => (hr j).trans ?_, fun j hj => (hp j hj).trans ?_⟩ <;>
        dsimp only [step] <;> by_cases hi : i ∈ C₀ <;> simp only [hi, ↓reduceIte]
      · exact update_initRecord_eq acc.parties i j _
      · exact Function.update_of_ne (fun h : j = i => hj (h.symm ▸ hi)) _ _
  have happ : (ρ.toWriteOnceAdaptiveHybrid mem).applyInitialCorruptions κ C₀ sρ =
      { sρ with inner := (List.finRange n).foldl step sρ.inner } :=
    AdaptiveHybridProtocol.withWriteOnce_applyInitialCorruptions_eq
      { machine := ρ.withInitRecord.toMachine, view := fun _ i d => (d.parties i).state
        onCorrupt := (ρ.withInitRecord.toAdaptiveHybrid .erasing).onCorrupt
        memory := .erasing } mem κ C₀ sρ
  obtain ⟨hrec, hhon⟩ := hfold (List.finRange n) sρ.inner
  refine ⟨rfl, rfl, rfl, ?_, fun i => ?_, sσ, hsσ, rfl⟩
  · dsimp only [composeRouterInit, composeInit]
    rw [happ]
    exact htapes
  · dsimp only [composeRouterInit, composeInit]
    rw [happ]
    dsimp only
    obtain ⟨hsupp, hist⟩ := hparties i
    refine ⟨?_, fun hi => ?_⟩
    · have hst : (((List.finRange n).foldl step sρ.inner).parties i).initRecord.initState =
          (sρ.inner.parties i).state :=
        (congrArg PartyInitRecord.initState (hrec i)).trans hist
      exact Eq.mpr (congrArg (· ∈ (recordInitCoins (ρ.initParty κ i)).eval.support)
        (congrArg₂ Prod.mk hst (congrArg PartyInitRecord.initCoins (hrec i)))) hsupp
    · exact (congrArg InitLoggedState.state (hhon i hi)).trans
        (hist.symm.trans (congrArg (fun p => p.initRecord.initState) (hhon i hi).symm))

/-- Single party-`i` activation `.inl (i, x)` on
`composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ`: appends one `PartyActivationRecord` whose
`coins` come from `recordOracleCoins` on `ρ.onInput κ i x` executed against `subPartyMachine σ κ`,
leaves all `j ≠ i` outer states and tapes unchanged, and keeps every `initRecord` immutable. -/
theorem mem_support_compose_toWriteOnce_handle_input (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ) (κ : ℕ) (i : Fin n) (x : In)
    (s : ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).machine κ).State)
    {out : Option Out}
    {s' : ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).machine κ).State}
    (hs : (out, s') ∈ (closeEval
      ((((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).machine κ).handle
        (.inl (i, x))).run s)).support) :
    s.outer.inner.TapePrefix s'.outer.inner ∧
      (∃ r, s'.outer.inner.tapes i = s.outer.inner.tapes i ++ [r] ∧
        r.input = x ∧ r.output = out ∧ r.postView = (s'.outer.inner.inner.parties i).state ∧
        (((out, ((s'.outer.inner.inner.parties i).state, s'.outer.inner.inner.net)), r.coins),
          s'.sub) ∈ (closeEval ((subPartyMachine σ κ).runFrom (recordOracleCoins (liftOwnParty i
            ((ρ.onInput κ i x).run ((s.outer.inner.inner.parties i).state,
              s.outer.inner.inner.net)))) s.sub)).support) ∧
      (∀ j, j ≠ i → s'.outer.inner.tapes j = s.outer.inner.tapes j ∧
        s'.outer.inner.inner.parties j = s.outer.inner.inner.parties j) ∧
      (∀ j, (s'.outer.inner.inner.parties j).initRecord =
        (s.outer.inner.inner.parties j).initRecord) ∧
      s'.outer.corrupted = s.outer.corrupted := by
  have hstep : (((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).handle (.inl (i, x))).run
      s.outer.inner =
      recordOracleCoins (liftOwnParty i
        ((ρ.onInput κ i x).run ((s.outer.inner.inner.parties i).state,
          s.outer.inner.inner.net))) >>= fun ⟨⟨out₁, st₁, ns₁⟩, cs⟩ =>
        let d' : DistributedState n (InitLoggedState ρ.PartyState) ρ.NetState :=
          { parties := Function.update s.outer.inner.inner.parties i
              { s.outer.inner.inner.parties i with state := st₁ }
            net := ns₁ }
        let rec_ : PartyActivationRecord In Out ρ.PartyState :=
          { input := x, output := out₁, coins := cs, postView := (d'.parties i).state }
        pure (out₁,
          { inner := d'
            tapes := fun j => if j = i then s.outer.inner.tapes i ++ [rec_]
              else s.outer.inner.tapes j }) := by
    dsimp only [DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
      AdaptiveHybridProtocol.withWriteOnce, DistributedHybridProtocol.toMachine,
      DistributedHybridProtocol.withInitRecord, StateT.run, recordOracleCoins]
    simp only [liftOwnParty_bind, liftOwnParty_pure, bind_assoc, pure_bind,
      recordOracleCoinsFrom_bind, recordOracleCoinsFrom_pure]
  dsimp only [composeAdaptive, StateT.run] at hs
  obtain ⟨⟨⟨out₀, o'⟩, sSub'⟩, hrf, hs'⟩ := mem_support_closeEval_bind.mp hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hs')
  have hrfEq := (congrArg (fun p => (subPartyMachine σ κ).runFrom p s.sub) hstep).trans
    (Machine.runFrom_bind (subPartyMachine σ κ) _ _ s.sub)
  have hrf' := Eq.mp (congrArg (fun p => ((out, o'), sSub') ∈ (closeEval p).support) hrfEq) hrf
  obtain ⟨⟨⟨⟨out₁, st', ns'⟩, coins⟩, sSub₁⟩, hrun, hfin⟩ := mem_support_closeEval_bind.mp hrf'
  have hfin' := Eq.mp (congrArg (fun p => ((out, o'), sSub') ∈ (closeEval p).support)
    (Machine.runFrom_pure (subPartyMachine σ κ) _ sSub₁)) hfin
  obtain ⟨hpair, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hfin')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  dsimp only [AdaptiveHybridProtocol.recordSnapshot]
  refine ⟨fun j => ?_, ⟨_, ite_eq_left rfl, rfl, rfl, rfl, ?_⟩,
    fun j hj => ⟨ite_eq_right hj, Function.update_of_ne hj _ _⟩,
    fun j => update_initRecord_eq s.outer.inner.inner.parties i j st', rfl⟩
  · by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte, List.prefix_append]
    · simp only [hj, ↓reduceIte, List.prefix_refl]
  · have hup := congrArg InitLoggedState.state (Function.update_self i
      { state := st', initRecord := (s.outer.inner.inner.parties i).initRecord }
      s.outer.inner.inner.parties)
    dsimp only at hup
    exact Eq.mpr (congrArg (fun t => (((out, t, ns'), coins), sSub') ∈ _) hup) hrun

/-- Every composed network activation `.inr q` leaves every party's outer state, `initRecord`, outer
tape, and `outer.corrupted` unchanged; an outer `.inl nq` query also leaves `s.sub` unchanged. -/
theorem mem_support_compose_toWriteOnce_handle_net (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ) (κ : ℕ)
    (q : NetQ ⊕ RoutedNetQ n SubIn NQ)
    (s : ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).machine κ).State)
    {r : NetR ⊕ RoutedNetR SubOut NR}
    {s' : ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).machine κ).State}
    (hs : (r, s') ∈ (closeEval
      ((((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).machine κ).handle
        (.inr q)).run s)).support) :
    s'.outer.inner.tapes = s.outer.inner.tapes ∧
      s'.outer.inner.inner.parties = s.outer.inner.inner.parties ∧
      s'.outer.corrupted = s.outer.corrupted ∧
      (∀ nq, q = .inl nq → s'.sub = s.sub) := by
  rcases q with nq | (⟨j, subX⟩ | nq)
  · have hstep : (((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).handle (.inr nq)).run
        s.outer.inner =
        ProbOracleComp.sample ((ρ.onNet κ nq).run s.outer.inner.inner.net) >>=
          fun ⟨r₀, ns'⟩ => pure (r₀, { s.outer.inner with
            inner := { s.outer.inner.inner with net := ns' } }) := by
      dsimp only [DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
        AdaptiveHybridProtocol.withWriteOnce, DistributedHybridProtocol.toMachine,
        DistributedHybridProtocol.withInitRecord, StateT.run]
      simp only [bind_assoc, pure_bind]
    dsimp only [composeAdaptive, StateT.run] at hs
    obtain ⟨⟨⟨r₀, o'⟩, sSub'⟩, hrf, hs'⟩ := mem_support_closeEval_bind.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hs')
    have hrfEq := ((congrArg (fun p => (subPartyMachine σ κ).runFrom p s.sub) hstep).trans
      (Machine.runFrom_bind (subPartyMachine σ κ) _ _ s.sub)).trans
      ((congrArg (· >>= _) (Machine.runFrom_sample (subPartyMachine σ κ) _ s.sub)).trans
        (bind_map_left _ _ _))
    have hrf' := Eq.mp (congrArg (fun p => ((r₀, o'), sSub') ∈ (closeEval p).support) hrfEq) hrf
    obtain ⟨⟨_, _⟩, _, hfin⟩ := mem_support_closeEval_bind.mp hrf'
    have hfin' := Eq.mp (congrArg (fun p => ((r₀, o'), sSub') ∈ (closeEval p).support)
      (Machine.runFrom_pure (subPartyMachine σ κ) _ s.sub)) hfin
    obtain ⟨hpair, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hfin')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  · dsimp only [composeAdaptive, StateT.run] at hs
    by_cases hj : j ∈ s.sub.corrupted <;> simp only [hj, ↓reduceIte] at hs
    · obtain ⟨⟨_, _⟩, _, hs'⟩ := mem_support_closeEval_bind.mp hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hs')
      exact ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hs)
      exact ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
  · dsimp only [composeAdaptive, StateT.run] at hs
    obtain ⟨⟨_, _⟩, _, hs'⟩ := mem_support_closeEval_bind.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hs')
    exact ⟨rfl, rfl, rfl, fun _ h => by cases h⟩

/-- Across any `adaptiveRouter` run of `composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ` (for
any subroutine `σ`), outer tapes grow append-only (`TapePrefix`), outer `initRecord`s stay
immutable, and `corrupted` grows monotonically. -/
theorem adaptiveRouter_compose_toWriteOnce_monotone (mode : CorruptionMode) (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ) (κ : ℕ) (C₀ : Finset (Fin n)) {α : Type}
    (prog : ProbOracleComp (adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
      (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState) Viewσ)) α)
    (rs : CompWriteOnceRouterState ρ mem σ κ) {a : α} {rs' : CompWriteOnceRouterState ρ mem σ κ}
    (hx : (a, rs') ∈ (closeEval
      ((adaptiveRouter mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) κ C₀).runFrom
        prog rs)).support) :
    rs.inner.outer.inner.TapePrefix rs'.inner.outer.inner ∧
      (∀ j, (rs'.inner.outer.inner.inner.parties j).initRecord =
        (rs.inner.outer.inner.inner.parties j).initRecord) ∧
      rs.corrupted ⊆ rs'.corrupted :=
  adaptiveRouter_runFrom_inv mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ)
    κ C₀ (fun _ => True)
    (fun s₁ C₁ s₂ C₂ => s₁.outer.inner.TapePrefix s₂.outer.inner ∧
      (∀ j, (s₂.outer.inner.inner.parties j).initRecord =
        (s₁.outer.inner.inner.parties j).initRecord) ∧ C₁ ⊆ C₂)
    (fun _ _ => ⟨.refl _, fun _ => rfl, Finset.Subset.rfl⟩)
    (fun ⟨ht₁, hr₁, hc₁⟩ ⟨ht₂, hr₂, hc₂⟩ =>
      ⟨ht₁.trans ht₂, fun j => (hr₂ j).trans (hr₁ j), hc₁.trans hc₂⟩)
    (fun i x s _ _ _ _ hs =>
      let ⟨ht, _, _, hr, _⟩ := mem_support_compose_toWriteOnce_handle_input ρ mem σ κ i x s hs
      ⟨ht, hr, Finset.Subset.rfl⟩)
    (fun nq s _ _ _ hs =>
      let ⟨ht, hp, _, _⟩ := mem_support_compose_toWriteOnce_handle_net ρ mem σ κ nq s hs
      ⟨fun j => ht ▸ List.prefix_refl _, fun j => congrArg (fun f => (f j).initRecord) hp,
        Finset.Subset.rfl⟩)
    (fun i s _ _ _ => by
      dsimp only [composeAdaptive]
      by_cases hi : i ∈ s.outer.corrupted <;> simp only [hi, ↓reduceIte]
      · exact ⟨.refl _, fun _ => trivial, Finset.subset_insert _ _⟩
      · exact ⟨.refl _, fun j => update_initRecord_eq _ i j _, Finset.subset_insert _ _⟩)
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) rs hx

/-- Outer per-party isolation across `composeAdaptive` for an arbitrary subroutine `σ`: an
uncorrupted party `j ∉ rs.corrupted` neither activated on `.inl (.party j _)` nor corrupted by
`prog` keeps its outer state, `initRecord`, `tape`, and outer `CorruptionReport` unchanged. -/
theorem adaptiveRouter_compose_toWriteOnce_outer_party_eq
    (mode : CorruptionMode) (mem : PartyMemory)
    (σ : AdaptiveProtocol n SubIn SubOut NQ NR Viewσ) (κ : ℕ) (C₀ : Finset (Fin n))
    (j : Fin n) {α : Type}
    (prog : ProbOracleComp (adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
      (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState) Viewσ)) α)
    (hprog : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => (∀ x, q ≠ .inl (.party j x)) ∧ q ≠ .inr (.corrupt j))
      prog)
    (rs : CompWriteOnceRouterState ρ mem σ κ) (hj : j ∉ rs.corrupted)
    {a : α} {rs' : CompWriteOnceRouterState ρ mem σ κ}
    (hx : (a, rs') ∈ (closeEval
      ((adaptiveRouter mode (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) κ C₀).runFrom
        prog rs)).support) :
    j ∉ rs'.corrupted ∧
      rs'.inner.outer.inner.inner.parties j = rs.inner.outer.inner.inner.parties j ∧
      rs'.inner.outer.inner.tapes j = rs.inner.outer.inner.tapes j ∧
      ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).corruptionReport κ j
          rs').current.outer =
        ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ).corruptionReport κ j
          rs).current.outer := by
  obtain ⟨hcor, hpar, htap⟩ := adaptiveRouter_runFrom_inv mode
    (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) σ) κ C₀
    (fun q => (∀ x, q ≠ .inl (.party j x)) ∧ q ≠ .inr (.corrupt j))
    (fun s₁ C₁ s₂ C₂ => j ∉ C₁ → j ∉ C₂ ∧
      s₂.outer.inner.inner.parties j = s₁.outer.inner.inner.parties j ∧
      s₂.outer.inner.tapes j = s₁.outer.inner.tapes j)
    (fun _ _ h => ⟨h, rfl, rfl⟩)
    (fun h₁ h₂ h =>
      let ⟨hc₁, hp₁, ht₁⟩ := h₁ h
      let ⟨hc₂, hp₂, ht₂⟩ := h₂ hc₁
      ⟨hc₂, hp₂.trans hp₁, ht₂.trans ht₁⟩)
    (fun i x s _ _ _ hq hs hj' =>
      let hji : j ≠ i := hq.elim
        (fun ⟨_, hne, _⟩ h => hne x (congrArg (fun k => Sum.inl (AdaptivePartyQ.party k x)) h.symm))
        (fun ⟨hi, _⟩ h => hj' (h ▸ hi))
      let ⟨_, _, hoth, _, _⟩ := mem_support_compose_toWriteOnce_handle_input ρ mem σ κ i x s hs
      ⟨hj', (hoth j hji).2, (hoth j hji).1⟩)
    (fun nq s _ _ _ hs hj' =>
      let ⟨ht, hp, _, _⟩ := mem_support_compose_toWriteOnce_handle_net ρ mem σ κ nq s hs
      ⟨hj', congrFun hp j, congrFun ht j⟩)
    (fun i s C _ ⟨_, hne⟩ hj' => by
      have hji : j ≠ i := fun h => hne (congrArg (fun k => Sum.inr (AdaptiveNetQ.corrupt k)) h.symm)
      have hjins : j ∉ insert i C := by simpa only [Finset.mem_insert, not_or] using ⟨hji, hj'⟩
      dsimp only [composeAdaptive]
      by_cases hi : i ∈ s.outer.corrupted
      · simp [hi, hjins]
      · simp only [hi, ↓reduceIte]
        exact ⟨hjins, Function.update_of_ne hji _ _, rfl⟩)
    prog hprog rs hx hj
  refine ⟨hcor, hpar, htap, congrArg₂ CorruptionReport.mk ?_ rfl⟩
  change DistributedWriteOnceView.mk (rs'.inner.outer.inner.inner.parties j).state
      (if mem = .nonErasing then some (rs'.inner.outer.inner.inner.parties j).initRecord else none)
      (if mem = .nonErasing then some (rs'.inner.outer.inner.tapes j) else none) =
    DistributedWriteOnceView.mk (rs.inner.outer.inner.inner.parties j).state
      (if mem = .nonErasing then some (rs.inner.outer.inner.inner.parties j).initRecord else none)
      (if mem = .nonErasing then some (rs.inner.outer.inner.tapes j) else none)
  exact congrArg₂ (fun p t => DistributedWriteOnceView.mk p.state
    (if mem = .nonErasing then some p.initRecord else none)
    (if mem = .nonErasing then some t else none)) hpar htap

private theorem compose_dist_sub_handle_input
    (P : DistributedProtocol n SubIn SubOut NQ NR) (memρ memσ : PartyMemory) (κ : ℕ)
    (i : Fin n) (x : In)
    (s : ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ)
      (P.toWriteOnceAdaptive memσ)).machine κ).State)
    {out : Option Out} {s'}
    (hs : (out, s') ∈ (closeEval
      ((((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ)
        (P.toWriteOnceAdaptive memσ)).machine κ).handle (.inl (i, x))).run s)).support) :
    s.sub.inner.TapePrefix s'.sub.inner ∧
      (∀ j, (s'.sub.inner.inner.parties j).initRecord =
        (s.sub.inner.inner.parties j).initRecord) ∧
      (∀ j, j ≠ i → s'.sub.inner.tapes j = s.sub.inner.tapes j ∧
        s'.sub.inner.inner.parties j = s.sub.inner.inner.parties j) ∧
      s'.sub.corrupted = s.sub.corrupted := by
  obtain ⟨_, ⟨_, _, _, _, _, hrun⟩, _, _, _⟩ :=
    mem_support_compose_toWriteOnce_handle_input ρ memρ (P.toWriteOnceAdaptive memσ) κ i x s hs
  refine Machine.mem_support_closeEval_runFrom_invariant
    (subPartyMachine (P.toWriteOnceAdaptive memσ) κ) (fun q => q.1 = i)
    (fun s₁ s₂ => s₁.inner.TapePrefix s₂.inner ∧
      (∀ j, (s₂.inner.inner.parties j).initRecord = (s₁.inner.inner.parties j).initRecord) ∧
      (∀ j, j ≠ i → s₂.inner.tapes j = s₁.inner.tapes j ∧
        s₂.inner.inner.parties j = s₁.inner.inner.parties j) ∧ s₂.corrupted = s₁.corrupted)
    (fun _ => ⟨.refl _, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩)
    (fun ⟨ht₁, hr₁, ho₁, hc₁⟩ ⟨ht₂, hr₂, ho₂, hc₂⟩ =>
      ⟨ht₁.trans ht₂, fun j => (hr₂ j).trans (hr₁ j),
       fun j hj => ⟨(ho₂ j hj).1.trans (ho₁ j hj).1, (ho₂ j hj).2.trans (ho₁ j hj).2⟩,
       hc₂.trans hc₁⟩)
    _ (queriesSatisfy_recordOracleCoins (queriesSatisfy_liftOwnParty i _)) s.sub hrun
    fun ⟨k, subX⟩ st {y} hk hy => ?_
  dsimp only at hk
  subst hk
  dsimp only [subPartyMachine, StateT.run] at hy
  by_cases hi : k ∈ st.corrupted <;> simp only [hi, ↓reduceIte] at hy
  · exact (mem_support_closeEval_pure.mp hy) ▸ ⟨.refl _, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  · obtain ⟨⟨_, u⟩, hu, hy'⟩ := mem_support_closeEval_bind.mp hy
    obtain ⟨ht, _, hoth, hr⟩ := P.mem_support_toWriteOnceAdaptive_handle_input memσ κ k subX _ hu
    exact (mem_support_closeEval_pure.mp hy') ▸ ⟨ht, hr, hoth, rfl⟩

private theorem compose_dist_sub_handle_net
    (P : DistributedProtocol n SubIn SubOut NQ NR) (memρ memσ : PartyMemory) (κ : ℕ)
    (nq : NetQ ⊕ RoutedNetQ n SubIn NQ)
    (s : ((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ)
      (P.toWriteOnceAdaptive memσ)).machine κ).State)
    {r : NetR ⊕ RoutedNetR SubOut NR} {s'}
    (hs : (r, s') ∈ (closeEval
      ((((composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ)
        (P.toWriteOnceAdaptive memσ)).machine κ).handle (.inr nq)).run s)).support) :
    s.sub.inner.TapePrefix s'.sub.inner ∧
      (∀ j, (s'.sub.inner.inner.parties j).initRecord =
        (s.sub.inner.inner.parties j).initRecord) ∧
      (∀ j, j ∉ s.sub.corrupted → s'.sub.inner.tapes j = s.sub.inner.tapes j ∧
        s'.sub.inner.inner.parties j = s.sub.inner.inner.parties j) ∧
      s'.sub.corrupted = s.sub.corrupted := by
  rcases nq with q | (⟨k, subX⟩ | q)
  · obtain ⟨_, _, _, hsub⟩ := mem_support_compose_toWriteOnce_handle_net ρ memρ _ κ (.inl q) s hs
    rw [hsub q rfl]
    exact ⟨.refl _, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  · dsimp only [composeAdaptive, StateT.run] at hs
    by_cases hk : k ∈ s.sub.corrupted <;> simp only [hk, ↓reduceIte] at hs
    · obtain ⟨⟨_, u⟩, hu, hfin⟩ := mem_support_closeEval_bind.mp hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hfin)
      obtain ⟨ht, _, hoth, hr⟩ := P.mem_support_toWriteOnceAdaptive_handle_input memσ κ k subX _ hu
      exact ⟨ht, hr, fun j hj => hoth j (fun h => hj (h ▸ hk)), rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hs)
      exact ⟨.refl _, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  · dsimp only [composeAdaptive, StateT.run] at hs
    obtain ⟨⟨_, u⟩, hu, hfin⟩ := mem_support_closeEval_bind.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_support_closeEval_pure.mp hfin)
    obtain ⟨ht, hp⟩ := P.mem_support_toWriteOnceAdaptive_handle_net memσ κ q _ hu
    exact ⟨fun j => ht ▸ List.prefix_refl _, fun j => congrArg (fun f => (f j).initRecord) hp,
      fun j _ => ⟨congrFun ht j, congrFun hp j⟩, rfl⟩

/-- End-to-end write-once monotonicity for
`composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ) (P.toWriteOnceAdaptive memσ)`: both outer and
subroutine tapes grow append-only (`TapePrefix`), both `initRecord`s stay immutable, and `corrupted`
grows monotonically. -/
theorem adaptiveRouter_compose_toWriteOnce_dist_monotone (mode : CorruptionMode)
    (P : DistributedProtocol n SubIn SubOut NQ NR) (memρ memσ : PartyMemory)
    (κ : ℕ) (C₀ : Finset (Fin n)) {α : Type}
    (prog : ProbOracleComp (adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
      (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState)
        (DistributedWriteOnceView SubIn SubOut P.PartyState))) α)
    (rs : CompWriteOnceRouterState ρ memρ (P.toWriteOnceAdaptive memσ) κ)
    {a : α} {rs' : CompWriteOnceRouterState ρ memρ (P.toWriteOnceAdaptive memσ) κ}
    (hx : (a, rs') ∈ (closeEval ((adaptiveRouter mode
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ) (P.toWriteOnceAdaptive memσ))
      κ C₀).runFrom prog rs)).support) :
    rs.inner.outer.inner.TapePrefix rs'.inner.outer.inner ∧
      (∀ j, (rs'.inner.outer.inner.inner.parties j).initRecord =
        (rs.inner.outer.inner.inner.parties j).initRecord) ∧
      rs.inner.sub.inner.TapePrefix rs'.inner.sub.inner ∧
      (∀ j, (rs'.inner.sub.inner.inner.parties j).initRecord =
        (rs.inner.sub.inner.inner.parties j).initRecord) ∧
      rs.corrupted ⊆ rs'.corrupted := by
  obtain ⟨hOt, hOr, hC⟩ := adaptiveRouter_compose_toWriteOnce_monotone ρ mode memρ _ κ C₀ prog rs hx
  obtain ⟨hSt, hSr⟩ := adaptiveRouter_runFrom_inv mode
    (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ) (P.toWriteOnceAdaptive memσ))
    κ C₀ (fun _ => True)
    (fun s₁ _ s₂ _ => s₁.sub.inner.TapePrefix s₂.sub.inner ∧
      ∀ j, (s₂.sub.inner.inner.parties j).initRecord = (s₁.sub.inner.inner.parties j).initRecord)
    (fun _ _ => ⟨.refl _, fun _ => rfl⟩)
    (fun ⟨ht₁, hr₁⟩ ⟨ht₂, hr₂⟩ => ⟨ht₁.trans ht₂, fun j => (hr₂ j).trans (hr₁ j)⟩)
    (fun i x s _ _ _ _ hs =>
      let ⟨ht, hr, _, _⟩ := compose_dist_sub_handle_input ρ P memρ memσ κ i x s hs
      ⟨ht, hr⟩)
    (fun nq s _ _ _ hs =>
      let ⟨ht, hr, _, _⟩ := compose_dist_sub_handle_net ρ P memρ memσ κ nq s hs
      ⟨ht, hr⟩)
    (fun i s _ _ _ => by
      dsimp only [composeAdaptive]
      by_cases hi : i ∈ s.sub.corrupted <;> simp only [hi, ↓reduceIte]
      · exact ⟨.refl _, fun _ => trivial⟩
      · exact ⟨.refl _, fun j => update_initRecord_eq _ i j _⟩)
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) rs hx
  exact ⟨hOt, hOr, hSt, hSr, hC⟩

/-- Full composed per-party isolation and `CorruptionReport` non-leakage for
`composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ) (P.toWriteOnceAdaptive memσ)`: an uncorrupted
party `j` (`j ∉ rs.corrupted`, `j ∉ rs.inner.sub.corrupted`) neither activated on
`.inl (.party j _)` nor corrupted by `prog` keeps both outer and subroutine states, `initRecord`s,
`tape`s, and its entire composed `CorruptionReport` unchanged. -/
theorem adaptiveRouter_compose_toWriteOnce_dist_party_eq (mode : CorruptionMode)
    (P : DistributedProtocol n SubIn SubOut NQ NR) (memρ memσ : PartyMemory)
    (κ : ℕ) (C₀ : Finset (Fin n)) (j : Fin n) {α : Type}
    (prog : ProbOracleComp (adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
      (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView (DistributedWriteOnceView In Out ρ.PartyState)
        (DistributedWriteOnceView SubIn SubOut P.PartyState))) α)
    (hprog : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => (∀ x, q ≠ .inl (.party j x)) ∧ q ≠ .inr (.corrupt j))
      prog)
    (rs : CompWriteOnceRouterState ρ memρ (P.toWriteOnceAdaptive memσ) κ)
    (hj : j ∉ rs.corrupted) (hjSub : j ∉ rs.inner.sub.corrupted)
    {a : α} {rs' : CompWriteOnceRouterState ρ memρ (P.toWriteOnceAdaptive memσ) κ}
    (hx : (a, rs') ∈ (closeEval ((adaptiveRouter mode
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ) (P.toWriteOnceAdaptive memσ))
      κ C₀).runFrom prog rs)).support) :
    j ∉ rs'.corrupted ∧ j ∉ rs'.inner.sub.corrupted ∧
      rs'.inner.outer.inner.inner.parties j = rs.inner.outer.inner.inner.parties j ∧
      rs'.inner.outer.inner.tapes j = rs.inner.outer.inner.tapes j ∧
      rs'.inner.sub.inner.inner.parties j = rs.inner.sub.inner.inner.parties j ∧
      rs'.inner.sub.inner.tapes j = rs.inner.sub.inner.tapes j ∧
      (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ)
          (P.toWriteOnceAdaptive memσ)).corruptionReport κ j rs' =
        (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ)
          (P.toWriteOnceAdaptive memσ)).corruptionReport κ j rs := by
  obtain ⟨hcor, hOp, hOt, hOrep⟩ :=
    adaptiveRouter_compose_toWriteOnce_outer_party_eq ρ mode memρ _ κ C₀ j prog hprog rs hj hx
  obtain ⟨_, hScor, hSp, hSt⟩ := adaptiveRouter_runFrom_inv mode
    (composeAdaptive (ρ.toWriteOnceAdaptiveHybrid memρ) (P.toWriteOnceAdaptive memσ)) κ C₀
    (fun q => (∀ x, q ≠ .inl (.party j x)) ∧ q ≠ .inr (.corrupt j))
    (fun s₁ C₁ s₂ C₂ => j ∉ C₁ → j ∉ s₁.sub.corrupted → j ∉ C₂ ∧ j ∉ s₂.sub.corrupted ∧
      s₂.sub.inner.inner.parties j = s₁.sub.inner.inner.parties j ∧
      s₂.sub.inner.tapes j = s₁.sub.inner.tapes j)
    (fun _ _ h₁ h₂ => ⟨h₁, h₂, rfl, rfl⟩)
    (fun h₁ h₂ hc hs =>
      let ⟨hc₁, hs₁, hp₁, ht₁⟩ := h₁ hc hs
      let ⟨hc₂, hs₂, hp₂, ht₂⟩ := h₂ hc₁ hs₁
      ⟨hc₂, hs₂, hp₂.trans hp₁, ht₂.trans ht₁⟩)
    (fun i x s _ _ _ hq hs hjC hjS =>
      let hji : j ≠ i := hq.elim
        (fun ⟨_, hne, _⟩ h => hne x (congrArg (fun k => Sum.inl (AdaptivePartyQ.party k x)) h.symm))
        (fun ⟨hi, _⟩ h => hjC (h ▸ hi))
      let ⟨_, _, hoth, hcEq⟩ := compose_dist_sub_handle_input ρ P memρ memσ κ i x s hs
      ⟨hjC, hcEq ▸ hjS, (hoth j hji).2, (hoth j hji).1⟩)
    (fun nq s _ _ _ hs hjC hjS =>
      let ⟨_, _, hoth, hcEq⟩ := compose_dist_sub_handle_net ρ P memρ memσ κ nq s hs
      ⟨hjC, hcEq ▸ hjS, (hoth j hjS).2, (hoth j hjS).1⟩)
    (fun i s C _ ⟨_, hne⟩ hjC hjS => by
      have hji : j ≠ i := fun h => hne (congrArg (fun k => Sum.inr (AdaptiveNetQ.corrupt k)) h.symm)
      have hjC' : j ∉ insert i C := by simpa only [Finset.mem_insert, not_or] using ⟨hji, hjC⟩
      dsimp only [composeAdaptive]
      by_cases hi : i ∈ s.sub.corrupted
      · simp [hi, hjC', hjS]
      · simp only [hi, ↓reduceIte]
        exact ⟨hjC', by simpa only [Finset.mem_insert, not_or] using ⟨hji, hjS⟩,
          Function.update_of_ne hji _ _, rfl⟩)
    prog hprog rs hx hj hjSub
  have hSrep : (P.toWriteOnceAdaptive memσ).corruptionReport κ j rs'.inner.sub =
      (P.toWriteOnceAdaptive memσ).corruptionReport κ j rs.inner.sub :=
    congrArg₂ CorruptionReport.mk
      (congrArg₂ (fun p t => DistributedWriteOnceView.mk p.state
        (if memσ = .nonErasing then some p.initRecord else none)
        (if memσ = .nonErasing then some t else none)) hSp hSt) rfl
  exact ⟨hcor, hScor, hOp, hOt, hSp, hSt,
    congrArg₂ CorruptionReport.mk (congrArg₂ AdaptiveHybridView.mk hOrep hSrep) rfl⟩

end Isolation

/-! ### Inline per-party isolation and coin-exposure witness -/

section IsolationWitness

private def isoHybrid : DistributedHybridProtocol 2 Bool Bool Unit Unit Bool Bool where
  PartyState := Bool
  NetState := Unit
  initParty _ _ := (fun k => decide (k.val = 0)) <$> ProbComp.unifFin 1
  initNet _ := pure ()
  onInput _ _ x := fun (ps, ns) => do
    let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
    let r ← ProbOracleComp.query (spec := ownPartySpec Bool Bool) x
    return (r.map (xor (decide (k.val = 0))), (xor ps x, ns))
  onNet _ _ := pure ()
  onCorrupt _ _ ps := !ps

private def isoSub : DistributedProtocol 2 Bool Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ _ := pure false
  initNet _ := pure ()
  onInput _ _ x := fun (ps, ns) => do
    let k ← ProbComp.unifFin 1
    return (some (xor x (decide (k.val = 0))), (!ps, ns))
  onNet _ _ := pure ()
  onCorrupt _ _ ps := !ps

/-- Per-party isolation and coin-exposure witness: activating party `1` on `false`, calling outer
and subroutine `.net`, and corrupting party `1` leaves party `0`'s outer/sub tapes empty and full
`CorruptionReport` unchanged, while party `1` logs `1` outer coin, `1` subroutine coin, and `1`
init coin, and `onCorrupt` flips `state` to `!initState` without altering `initRecord`. -/
private example :
    let P := composeAdaptive (isoHybrid.toWriteOnceAdaptiveHybrid .nonErasing)
      (isoSub.toWriteOnceAdaptive .nonErasing)
    let R := adaptiveRouter .adaptive P 0 ∅
    let prog : ProbOracleComp (adaptiveProtocolSpec 2 Bool Bool
        (Unit ⊕ RoutedNetQ 2 Bool Unit) (Unit ⊕ RoutedNetR Bool Unit)
        (AdaptiveHybridView (DistributedWriteOnceView Bool Bool Bool)
          (DistributedWriteOnceView Bool Bool Bool))) Unit := do
      let _ ← ProbOracleComp.query (.inl (.party 1 false))
      let _ ← ProbOracleComp.query (.inr (.net (.inl ())))
      let _ ← ProbOracleComp.query (.inr (.net (.inr (.inr ()))))
      let _ ← ProbOracleComp.query (.inr (.corrupt 1))
      return ()
    ∀ rs₀ ∈ (ProbComp.eval R.init).support, ∀ y ∈ (closeEval (R.runFrom prog rs₀)).support,
      y.2.inner.outer.inner.tapes 0 = [] ∧ y.2.inner.sub.inner.tapes 0 = [] ∧
        P.corruptionReport 0 0 y.2 = P.corruptionReport 0 0 rs₀ ∧
        (y.2.inner.outer.inner.tapes 1).map (·.coins.length) = [1] ∧
        (y.2.inner.sub.inner.tapes 1).map (·.coins.length) = [1] ∧
        (y.2.inner.outer.inner.inner.parties 1).initRecord.initCoins.length = 1 ∧
        (y.2.inner.outer.inner.inner.parties 1).state =
          !(y.2.inner.outer.inner.inner.parties 1).initRecord.initState := by
  intro P R prog rs₀ hrs₀ ⟨_, rs'⟩ hx
  obtain ⟨hc₀, hcO₀, hcS₀, ht₀, hinit, sσ, hsσ, hsσEq⟩ :=
    mem_support_adaptiveRouter_compose_toWriteOnce_init isoHybrid .adaptive .nonErasing _ 0 ∅ hrs₀
  have hq : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True)
      fun q => (∀ x, q ≠ .inl (.party 0 x)) ∧ q ≠ .inr (.corrupt 0)) prog :=
    .bind (.query (by simp)) fun _ =>
      .bind (.query (by simp)) fun _ =>
      .bind (.query (by simp)) fun _ =>
      .bind (.query (by simp)) fun _ => .pure ()
  obtain ⟨_, _, _, hOt0, _, hSt0, hrep0⟩ := adaptiveRouter_compose_toWriteOnce_dist_party_eq
    isoHybrid .adaptive isoSub .nonErasing .nonErasing 0 ∅ 0 prog hq rs₀
    (by simp [hc₀]) (by simp [hcS₀]) hx
  obtain ⟨_, _, hsubT⟩ := (isoSub.mem_support_toWriteOnceAdaptive_init_iff .nonErasing 0 sσ).mp hsσ
  have hsubT0 : rs₀.inner.sub.inner.tapes = fun _ => [] := by
    have happ := withWriteOnce_applyInitialCorruptions_eq
      { machine := isoSub.withInitRecord.toMachine, view := fun _ i d => (d.parties i).state
        onCorrupt := (isoSub.withInitRecord.toAdaptive .erasing).onCorrupt, memory := .erasing }
      .nonErasing 0 ∅ sσ
    exact (congrArg WriteOnceState.tapes (hsσEq.trans happ)).trans hsubT
  obtain ⟨hi1, hst1⟩ := hinit 1
  simp only [isoHybrid, map_eq_pure_bind, recordInitCoins_bind, recordInitCoins_unifFin,
    recordInitCoins_pure, List.append_nil, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure] at hi1
  obtain ⟨k₀, _, hk₀⟩ := (PMF.mem_support_bind_iff _ _ _).mp hi1
  have hk₀ := (PMF.mem_support_pure_iff _ _).mp hk₀
  dsimp only [prog, R, P] at hx
  uc_norm! [adaptiveRouter, composeAdaptive, subPartyMachine,
    DistributedHybridProtocol.toWriteOnceAdaptiveHybrid, AdaptiveHybridProtocol.withWriteOnce,
    DistributedHybridProtocol.toMachine, DistributedHybridProtocol.withInitRecord,
    DistributedProtocol.toWriteOnceAdaptive, AdaptiveProtocol.withWriteOnce,
    DistributedProtocol.toMachine, DistributedProtocol.withInitRecord, isoHybrid, isoSub,
    StateT.run, hc₀, hcO₀, hcS₀, Finset.notMem_empty, ↓reduceIte, liftOwnParty_bind,
    liftOwnParty_sample, liftOwnParty_query, liftOwnParty_pure, recordOracleCoins,
    recordOracleCoinsFrom_bind, recordOracleCoinsFrom_sample_unifFin, recordOracleCoinsFrom_query,
    recordOracleCoinsFrom_pure, recordCoins, recordCoinsFrom_bind, recordCoinsFrom_sample_unifFin,
    recordCoinsFrom_pure, AdaptiveProtocol.recordSnapshot, AdaptiveHybridProtocol.recordSnapshot,
    List.nil_append] at hx
  obtain ⟨_, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  obtain ⟨_, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  obtain ⟨_, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  obtain ⟨_, _, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hx)
  clear hx
  refine ⟨by rw [hOt0, ht₀], by rw [hSt0, hsubT0], hrep0, ?_, ?_,
    by simp [DistributedHybridProtocol.toAdaptiveHybrid, (Prod.mk.inj hk₀).2], ?_⟩
  · simp only [↓reduceIte, ht₀]
    rfl
  · simp only [↓reduceIte, hsubT0]
    rfl
  · simp only [DistributedHybridProtocol.toAdaptiveHybrid, Function.update_self,
      hst1 (Finset.notMem_empty 1)]
    exact congrArg Bool.not (Bool.xor_false _)

end IsolationWitness

end Cslib.Crypto.Protocols.UC
