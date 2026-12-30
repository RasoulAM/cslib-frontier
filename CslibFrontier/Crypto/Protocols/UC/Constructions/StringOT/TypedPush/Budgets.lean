/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynWordRealize
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Equiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Sampling Budgets, External-Query Counts, and Word-State Equivalence for Typed-Push String OT

Original library infrastructure (independent formulation; no cited quantitative theorem, zero
computational hardness assumptions) establishing tightened per-activation sampling budgets, exact
per-activation external-query counts, and word-state and simulator `run` equivalences for the
fixed-length string-OT constructions (`stringOTProtocol`, `stringOTWordProtocol`,
`dynStringOTWordProtocol`, `stringOTSim`, and `stringOTSimWord`) inside `ucTypedPushSystem`.

* **Constant `2`-call sampling budgets:** because `fot Bool` is deterministic (`0` calls) and
  `stringOTWordProtocol` initializes purely, `stringOTProtocol`, `stringOTWordProtocol`, and
  `dynStringOTWordProtocol` each satisfy `Machine.IsBounded 2` (down from `8 * len k + 3 * k + 6`
  and `48 * len k + 18 * k + 38`).
* **Exact external-query counts:** `stringOTSimExtQueries` characterizes `Machine.IsExtQueryBounded`
  for both `stringOTSim` and `stringOTSimWord` across all message lengths and static corruption sets
  (`0` for `{0, 1}`, `2` for `∅`, `3` for `{0}`, `1` for `{1}` at length `0`, and `4` for `{1}` at
  positive length), strictly below the total-call bound `8`. The general lemmas on `hybridSim`,
  `dynHybridSim`, and `dynHybridSimWord` turn it into
  `max (stringOTSimExtQueries (len k) C) 1` for the composed simulators (down from `9` and `17`).
* **Equivalences:** `eval_run_stringOTWord_typedPush_eq` equates `stringOTWordProtocol` and
  `stringOTProtocol` at every `fuel` (including timeout mass);
  `eval_run_stringOTSimWord_typedPush_eq` and `eval_run_compSim_stringOTSimWord_typedPush_eq` equate
  `stringOTSimWord` and `stringOTSim` at sufficient fuel.

Reachable-run sampling budgets and zero-timeout completion need no string-OT-specific statement:
they are `isQueryBounded_run_ucTypedPushSystem` and `eval_run_ucTypedPushSystem_none_eq_zero` at the
budgets above.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.stringOTSimExtQueries`: exact worst-case external
  `fotFixedLen` queries per activation of `stringOTSim` and `stringOTSimWord`.

## Main results

* `stringOTProtocol_isBounded`, `stringOTWordProtocol_isBounded`,
  `dynStringOTWordProtocol_isBounded`: tightened constant `2`-call sampling budgets.
* `stringOTSim_isExtQueryBounded_iff`, `stringOTSimWord_isExtQueryBounded_iff`: exact external-query
  budgets.
* `eval_run_stringOTWord_typedPush_eq`, `eval_run_stringOTSimWord_typedPush_eq`,
  `eval_run_compSim_stringOTSimWord_typedPush_eq`: `run` distribution equivalences (including
  timeout mass).

## Scope and model boundary

All statements apply strictly to the embedded pull-model wrappers (`ucProtoComp`, `ucAdvComp`,
`ucEnvComp`) in `ucTypedPushSystem`, in the fixed two-party (`Fin 2`), static-corruption
(`C : Finset (Fin 2)`), dynamic-SID ideal `fot Bool`-hybrid model with inline authenticated `0 -> 1`
channel; no equivalence with polynomial-time ITM UC [Canetti2020] is claimed.
`stringOTSimExtQueries` is exact over all simulator states (`Machine.IsExtQueryBounded`);
`stringOTSim` is `noncomputable`, whereas `stringOTSimWord` is computable.

## References

* [G. Brassard, C. Crepeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987].
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [C. Crepeau, *Equivalence Between Two Flavours of Oblivious Transfers*][Crepeau1988].
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

/-! ### 1. Per-activation sampling budgets and every-fuel word-state equivalence -/

private theorem stringOTLoops_sampleZero (r0 r1 : List Bool) (b : Bool) :
    ∀ k, OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (sendBitOTLoop r0 r1 k) 0 ∧
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) (chooseBitOTLoop b k) 0 ∧
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) (pollBitOTLoop k) 0
  | 0 => ⟨.pure _ 0, .pure _ 0, .pure _ 0⟩
  | k + 1 =>
    let ⟨hs, hc, hp⟩ := stringOTLoops_sampleZero r0 r1 b k
    ⟨hs.bind_zero_left fun _ => (OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure,
     hc.bind_zero_left fun _ => (OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure,
     hp.bind_zero_left fun _ => (OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure⟩

private theorem stringOTHybrid_sampleCost (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput (List Bool)) ⊕ StringOTNetQ) (s : StringOTState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (((stringOTHybrid len κ C).handle q).run s) 2 := by
  have hub (m : ℕ) : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (ProbOracleComp.sample (spec := BitOTDynSpec) (uniformBits m)) 1 :=
    (Machine.isQueryBounded_sample (uniformBits_isQueryBounded m)).of_le fun x => by
      cases x <;> simp
  have hchoose (b : Bool) (k : ℕ) :=
    let ⟨_, hc, _⟩ := stringOTLoops_sampleZero [] [] b k
    hc
  have hpoll (k : ℕ) :=
    let ⟨_, _, hp⟩ := stringOTLoops_sampleZero [] [] false k
    hp
  rcases q with ⟨_, _ | b | _⟩ | (_ | _ | _ | _) <;>
    dsimp only [stringOTHybrid, StateT.run] <;> split_ifs
  all_goals first
    | exact .pure _ 2
    | exact ((hchoose b _).bind_pure).mono (Nat.zero_le 2)
    | exact ((hpoll _).bind_zero_right fun r => by
        cases r <;> cases s.receiver.choice <;> cases s.receiver.recvCipher <;>
          exact .pure _ 0).mono (Nat.zero_le 2)
    | (cases s.sender.msgs <;> dsimp only <;> (try split_ifs) <;>
        first
        | exact .pure _ 2
        | exact (hub _).bind fun r0 => (hub _).bind_zero_right fun r1 =>
            (stringOTLoops_sampleZero r0 r1 false _).1.bind_pure)
    | (rcases s.sender.msgs with _ | _ <;> rcases s.sender.masks with _ | ⟨_, _⟩ <;>
        first | exact .pure _ 2 | exact (hub _).bind fun _ => (hub _).bind_pure)
    | (cases s.sender.sentCipher <;> exact .pure _ 2)

/-- Tightened constant sampling-call budget for `stringOTProtocol len`: at most `2` calls per
activation (down from `8 * len κ + 3 * κ + 6` in `isBounded_stringOTProtocol`), because every
internal `fot Bool` subroutine call is deterministic (`0` calls). -/
theorem stringOTProtocol_isBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTProtocol len κ C).IsBounded 2 := by
  have hR : (dynSessionRouter (SID := ℕ) C ((fot Bool).toProtocol κ C)).IsBounded (2 * 0) :=
    SSP.isBounded_parFinLazy fun _ : ℕ => isBounded_routeCorrupt C (fot_isBounded Bool κ C)
  refine Machine.isBounded_comp_of_cost (c := 0) (.pure _ 0) hR.1 (Nat.zero_le 2) hR.2 fun q s => ?_
  rcases q with p | (oq | ⟨sid, sq⟩)
  · exact isCostBounded_liftDynParty_const (stringOTHybrid_sampleCost len κ C (.inl p) s)
  · exact isCostBounded_liftDynParty_const
      ((OracleComp.isCostBounded_run_map Sum.inl).mpr
        (stringOTHybrid_sampleCost len κ C (.inr oq) s))
  · exact ((OracleComp.isCostBounded_run_lift_map s).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (sid, Sum.inr sq)))).mono (Nat.zero_le 2)

private theorem stringOTWord_handle_map (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput (List Bool)) ⊕ StringOTCompNetQ)
    (s : (stringOTWordProtocol len κ C).State) :
    ((stringOTProtocol len κ C).handle q).run
        (Prod.map _root_.id (fun t : List (ℕ × OTState Bool) => fun sid => t.lookup sid) s) =
      Prod.map _root_.id
        (Prod.map _root_.id (fun t : List (ℕ × OTState Bool) => fun sid => t.lookup sid)) <$>
        ((stringOTWordProtocol len κ C).handle q).run s := by
  refine Machine.comp_handle_map_state (dynHybridWrap (stringOTHybrid len κ C))
    (dynSessionRouter C ((fot Bool).toProtocol κ C))
    (dynSessionRouterWord C ((fot Bool).toProtocol κ C))
    (fun t sid => t.lookup sid) (fun ⟨sid, e⟩ tbl => ?_) q s
  dsimp only [dynSessionRouter, dynSessionRouterWord, SSP.parFinLazy, parFinLazyWord, StateT.run]
  cases tbl.lookup sid <;>
    · rw [map_bind]
      refine bind_congr fun _ => ?_
      rw [map_bind]
      refine bind_congr fun ⟨_, _⟩ => ?_
      simp only [map_pure, Prod.map_apply, id_eq]
      exact congrArg (fun g => pure (_, g))
        (Cslib.ForMathlib.List.lookup_upsertAssoc_eq_functionUpdate sid _ tbl).symm

/-- Tightened constant sampling-call budget `2` for the word-state protocol
`stringOTWordProtocol len` (down from `8 * len κ + 3 * κ + 6`). -/
theorem stringOTWordProtocol_isBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTWordProtocol len κ C).IsBounded 2 :=
  (stringOTProtocol_isBounded len κ C).of_map_state
    (Prod.map _root_.id fun t sid => t.lookup sid) rfl (stringOTWord_handle_map len κ C)

/-- Tightened constant sampling-call budget `2` for the dynamic multi-session word-state protocol
`dynStringOTWordProtocol SID len` (down from `48 * len κ + 18 * κ + 38`), since `dynStringOTForward`
is deterministic and forwards at most one call to a purely initialized `stringOTWordProtocol`. -/
theorem dynStringOTWordProtocol_isBounded (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (dynStringOTWordProtocol SID len κ C).IsBounded 2 := by
  have hsub : (corruptRouter C (stringOTWordProtocol len κ C)).IsBounded 2 :=
    isBounded_routeCorrupt C (stringOTWordProtocol_isBounded len κ C)
  have hR : ∀ j tbl, OracleComp.IsQueryBounded
      (((dynSessionRouterWord (SID := SID) C
        (stringOTWordProtocol len κ C)).handle j).run tbl) 2 := by
    rintro ⟨sid, e⟩ tbl
    dsimp only [dynSessionRouterWord, parFinLazyWord, StateT.run]
    cases tbl.lookup sid <;>
      exact (OracleComp.IsCostBounded.pure _ 0).bind_zero_left fun st => (hsub.2 e st).bind_pure
  refine Machine.isBounded_comp_of_cost (c := 2) (.pure _ 0) (.pure _ 0) (Nat.zero_le 2) hR
    fun q s => ?_
  rcases q with ⟨i, req⟩ | (⟨⟩ | ⟨sid, sq⟩)
  · exact isCostBounded_liftDynParty_const
      ((OracleComp.isCostBounded_run_lift s).mpr (OracleComp.IsCostBounded.query (Sum.inr _)))
  · exact .pure _ 2
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (sid, Sum.inr sq)))

/-- Every-fuel `run` distribution equality (including timeout mass `none`) between
`stringOTWordProtocol len` and `stringOTProtocol len` inside `ucTypedPushSystem`, requiring no
query or fuel bounds. -/
theorem eval_run_stringOTWord_typedPush_eq {AdvQ AdvR : Type} (len : ℕ → ℕ)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (ucTypedPushSystem (stringOTWordProtocol len) A C Z κ) z fuel).eval =
      (run (ucTypedPushSystem (stringOTProtocol len) A C Z κ) z fuel).eval := by
  let rep : (stringOTWordProtocol len κ C).State → (stringOTProtocol len κ C).State :=
    Prod.map _root_.id fun t sid => t.lookup sid
  let repC : (corruptRouter C (stringOTWordProtocol len κ C)).State →
      (corruptRouter C (stringOTProtocol len κ C)).State := rep
  have hmapF {γ : Type} (q) (g : _ → γ) (s : (stringOTWordProtocol len κ C).State) :
      (g <$> (stringOTProtocol len κ C).handle q).run (rep s) =
        Prod.map _root_.id rep <$> (g <$> (stringOTWordProtocol len κ C).handle q).run s := by
    have hm : ((stringOTProtocol len κ C).handle q).run (rep s) =
        Prod.map _root_.id rep <$> ((stringOTWordProtocol len κ C).handle q).run s :=
      stringOTWord_handle_map len κ C q s
    rw [StateT.run_map, StateT.run_map, hm, Functor.map_map, Functor.map_map]
    rfl
  have hcr : ∀ q (s : (corruptRouter C (stringOTWordProtocol len κ C)).State),
      ((corruptRouter C (stringOTProtocol len κ C)).handle q).run (repC s) =
      Prod.map _root_.id repC <$>
        ((corruptRouter C (stringOTWordProtocol len κ C)).handle q).run s := by
    rintro (⟨i, x⟩ | ⟨i, x⟩ | nq) s
    · by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inl_of_mem _ _ hi, corruptRouter_handle_inl_of_mem _ _ hi]
        rfl
      · rw [corruptRouter_handle_inl_of_notMem _ _ hi, corruptRouter_handle_inl_of_notMem _ _ hi]
        exact stringOTWord_handle_map len κ C (.inl (i, x)) s
    · by_cases hi : i ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi, corruptRouter_handle_inr_inl_of_mem _ _ hi]
        exact hmapF (.inl (i, x)) Sum.inl s
      · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi,
          corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        rfl
    · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
      exact hmapF (.inr nq) Sum.inr s
  let pSig := ucNodeSig 2 (OTInput (List Bool)) (OTOutput (List Bool))
    StringOTCompNetQ StringOTCompNetR AdvQ AdvR .proto
  have hnode (q) (s : (corruptRouter C (stringOTWordProtocol len κ C)).State)
      (f : protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) q → PushOutcome pSig) :
      (Machine.closeProgram (((corruptRouter C (stringOTProtocol len κ C)).handle q).run (repC s))
          >>= fun y => pure (f y.1, y.2)).eval =
        PMF.map (Prod.map _root_.id repC)
          (Machine.closeProgram (((corruptRouter C (stringOTWordProtocol len κ C)).handle q).run s)
            >>= fun y => pure (f y.1, y.2)).eval := by
    rw [hcr q s, Machine.closeProgram_map]
    simp only [bind_pure_comp, Functor.map_map, ProbComp.eval_map, PMF.map_comp]
    rfl
  let sim : StateSim (ucTypedPushSystem (stringOTWordProtocol len) A C Z κ)
      (ucTypedPushSystem (stringOTProtocol len) A C Z κ) :=
    { wiring_eq := rfl, mapEnv := id, mapNode := fun | .adv => id | .proto => repC
      env_init := (PMF.map_id _).symm, env_handle := fun _ _ => (PMF.map_id _).symm
      node_init := fun
        | .adv => (PMF.map_id _).symm
        | .proto => (PMF.pure_map repC ({}, [])).symm
      node_handle := fun
        | .adv, _, _ => (PMF.map_id _).symm
        | .proto, ⟨.partyQuery, (i, x)⟩, s =>
          hnode (.inl (i, x)) s fun r => (.emit PushProtoOut.partyReply r : PushOutcome pSig)
        | .proto, ⟨.netQuery, rq⟩, s =>
          hnode (.inr rq) s fun r => (.emit PushProtoOut.netReply r : PushOutcome pSig) }
  simp only [run, ProbComp.eval_map, eval_runFull_eq_of_stateSim sim, PMF.map_comp]
  rfl

/-! ### 2. Exact per-activation external-query budgets for `stringOTSim` and `stringOTSimWord` -/

/-- Exact worst-case number of external `fotFixedLen` queries issued in a single activation of
`stringOTSim len κ C` (and `stringOTSimWord len κ C`) at message length `l = len κ` and static
corruption set `C`: `0` for `{0, 1}`, `3` for `{0}`, `1` for `{1}` when `l = 0`, `4` for `{1}`
when `0 < l`, and `2` for `∅`. -/
@[expose] def stringOTSimExtQueries (l : ℕ) (C : Finset (Fin 2)) : ℕ :=
  if (0 : Fin 2) ∈ C then
    if (1 : Fin 2) ∈ C then 0 else 3
  else
    if (1 : Fin 2) ∈ C then (if l = 0 then 1 else 4) else 2

private theorem extQB_bind_sub {α β : Type} {p : ProbOracleComp IdealNetSpec α}
    {k : α → ProbOracleComp IdealNetSpec β} {n r : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p n) (hk : ∀ a, ProbOracleComp.IsQueryBounded (k a) (r - n))
    (hle : n ≤ r := by omega) :
    ProbOracleComp.IsQueryBounded (p >>= k) r :=
  (hp.bind hk).mono (by omega)

private theorem extQB_ite {α : Type} {c : Prop} {inst : Decidable c}
    {a b : ProbOracleComp IdealNetSpec α} {r : ℕ}
    (ha : ProbOracleComp.IsQueryBounded a r) (hb : ProbOracleComp.IsQueryBounded b r) :
    ProbOracleComp.IsQueryBounded (@ite _ c inst a b) r := by
  split_ifs <;> assumption

private theorem extQB_option_elim {α β : Type} {o : Option α}
    {d : ProbOracleComp IdealNetSpec β} {f : α → ProbOracleComp IdealNetSpec β} {r : ℕ}
    (hd : ProbOracleComp.IsQueryBounded d r) (hf : ∀ a, ProbOracleComp.IsQueryBounded (f a) r) :
    ProbOracleComp.IsQueryBounded (o.elim d f) r := by
  cases o with
  | none => exact hd
  | some a => exact hf a

private theorem queryIdealStatus_extQB : ProbOracleComp.IsQueryBounded queryIdealStatus 1 :=
  machineWithinCalls_imp_queries (κ := 0) (D := fun _ => queryIdealStatus)
    queryIdealStatus_isQueryBounded

private theorem extractIdealMsg_extQB (b : Bool) :
    ProbOracleComp.IsQueryBounded (extractIdealMsg b) 3 :=
  machineWithinCalls_imp_queries (κ := 0) (D := fun _ => extractIdealMsg b)
    (extractIdealMsg_isQueryBounded b)

private theorem isSurjOn_of_eq_zero {l N : ℕ} (hl : l = 0)
    (A : Fin l → BitString N) (S : Finset (Fin N)) : IsSurjOn A S := by
  subst hl
  exact fun _ => ⟨fun _ => false, funext fun i => i.elim0⟩

private theorem not_isSurjOn_univ {l N : ℕ} (hl : l ≠ 0) (A : Fin l → BitString N) :
    ¬ IsSurjOn A Finset.univ := by
  intro h
  obtain ⟨x, hx⟩ := h (fun _ => true)
  have h0 := congrFun hx ⟨0, Nat.pos_of_ne_zero hl⟩
  have hm : maskAt Finset.univ x = 0 := funext fun i => by
    simp only [maskAt, Finset.mem_univ, ↓reduceIte]
    rfl
  simp [LinearHash.hash, hm] at h0

private theorem le_of_extQB_query_bind {α : Type}
    {q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor}
    {k : IdealNetSpec q → ProbOracleComp IdealNetSpec α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) n) (r : IdealNetSpec q) :
    1 ≤ n ∧ ProbOracleComp.IsQueryBounded (k r) (n - 1) :=
  let ⟨h1, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  ⟨h1, hk r⟩

private theorem le_of_extQB_status_bind {α : Type}
    {k : OTStatus → ProbOracleComp IdealNetSpec α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (queryIdealStatus >>= k) n) (st : OTStatus) :
    1 ≤ n ∧ ProbOracleComp.IsQueryBounded (k st) (n - 1) := by
  simp only [queryIdealStatus, bind_assoc] at h
  obtain ⟨h1, hk⟩ := le_of_extQB_query_bind h (.inr (.status st))
  exact ⟨h1, by simpa only [pure_bind] using hk⟩

private theorem three_le_of_extQB_extract_bind {α : Type} {b : Bool}
    {k : List Bool → ProbOracleComp IdealNetSpec α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (extractIdealMsg b >>= k) n) : 3 ≤ n := by
  simp only [extractIdealMsg, bind_assoc] at h
  obtain ⟨h1, r1⟩ := le_of_extQB_query_bind h (.inl none)
  obtain ⟨h2, r2⟩ := le_of_extQB_query_bind r1 (.inr .ack)
  obtain ⟨h3, _⟩ := le_of_extQB_query_bind r2 (.inl none)
  omega

private theorem two_le_of_extQB_query2 {α : Type}
    {q₁ q₂ : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor}
    {k : IdealNetSpec q₁ → IdealNetSpec q₂ → ProbOracleComp IdealNetSpec α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query q₁ >>= fun r₁ => ProbOracleComp.query q₂ >>= k r₁) n) : 2 ≤ n := by
  obtain ⟨h1, r1⟩ := le_of_extQB_query_bind h (.inl none)
  obtain ⟨h2, _⟩ := le_of_extQB_query_bind r1 (.inr .ack)
  omega

private theorem stringOTSim_extQB_le (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTSim len κ C).IsExtQueryBounded (stringOTSimExtQueries (len κ) C) := by
  intro q s
  have hq1 (x) := ProbOracleComp.IsQueryBounded.query (spec := IdealNetSpec) x
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    by_cases hl : len κ = 0 <;>
    rcases q with _ | (⟨⟩ | ⟨⟩ | _ | ⟨⟩) | ⟨sid, _ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩ <;>
    dsimp only [stringOTSim, StateT.run, simReadCipher, simReadCipherCorruptRecv,
      simDeliverCipher, simDeliverSub, simDeliverSubCorruptRecv, stringOTSimExtQueries] <;>
    simp only [h0, h1, hl, isSurjOn_of_eq_zero, not_true_eq_false, not_false_eq_true, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or,
      Bool.false_or, Bool.or_true, Bool.or_false, Bool.false_eq_true, and_false, false_and,
      ↓reduceIte] <;>
    repeat (first
      | with_reducible exact OracleComp.IsCostBounded.pure _ _
      | with_reducible refine extQB_ite ?_ ?_
      | with_reducible refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
      | with_reducible refine extQB_bind_sub queryIdealStatus_extQB fun _ => ?_
      | with_reducible refine extQB_bind_sub (extractIdealMsg_extQB _) fun _ => ?_
      | with_reducible refine extQB_bind_sub (hq1 _) fun _ => ?_
      | split)

private theorem stringOTSimWord_extQB_le (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTSimWord len κ C).IsExtQueryBounded (stringOTSimExtQueries (len κ) C) := by
  intro q s
  have hsw0 (b M sd rv) : isSurjWord b 0 M sd rv = true :=
    (isSurjWord_eq_true_iff b 0 M sd rv).mpr (isSurjOn_of_eq_zero rfl _ _)
  have hq1 (x) := ProbOracleComp.IsQueryBounded.query (spec := IdealNetSpec) x
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    by_cases hl : len κ = 0 <;>
    rcases q with _ | (⟨⟩ | ⟨⟩ | _ | ⟨⟩) | ⟨sid, _ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩ <;>
    dsimp only [stringOTSimWord, simHandleWord, StateT.run, simReadCipherWord,
      simReadCipherCorruptRecvWord, simDeliverCipherWord, simDeliverSubWord,
      simDeliverSubCorruptRecvWord, simDeliverSubCorruptRecvSomeWord,
      simDeliverSubCorruptRecvNoneExtWord, stringOTSimExtQueries] <;>
    simp only [h0, h1, hl, hsw0, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or,
      Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] <;>
    repeat (first
      | with_reducible exact OracleComp.IsCostBounded.pure _ _
      | with_reducible refine extQB_ite ?_ ?_
      | with_reducible refine extQB_option_elim ?_ fun _ => ?_
      | with_reducible refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
      | with_reducible refine extQB_bind_sub queryIdealStatus_extQB fun _ => ?_
      | with_reducible refine extQB_bind_sub (extractIdealMsg_extQB _) fun _ => ?_
      | with_reducible refine extQB_bind_sub (hq1 _) fun _ => ?_
      | split)

/-- Exact characterization of the per-activation external-query budget of `stringOTSim len κ C`
across all length schedules `len`, security parameters `κ`, and static corruption sets `C`
(including `len κ = 0`). -/
theorem stringOTSim_isExtQueryBounded_iff (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : ℕ) :
    (stringOTSim len κ C).IsExtQueryBounded q ↔ stringOTSimExtQueries (len κ) C ≤ q := by
  refine ⟨fun h => ?_, fun hq => (stringOTSim_extQB_le len κ C).mono hq⟩
  have hN := stringOTCount_pos len κ
  let c0 : StringOTCipher := ⟨[], [], [], []⟩
  have hall (st0 : OTState Bool) :
      ({ sub := Function.update (fun i => if i = 0 then st0 else { delivered := true }) 0
          { st0 with delivered := true }, recvCipher := some c0 } :
        StringOTSimState (stringOTCount len κ)).allDelivered = true :=
    (allDelivered_eq_true_iff _).mpr fun i => by by_cases hi : i.val = 0 <;> simp [hi]
  dsimp only [stringOTSimExtQueries]
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h0, h1, ↓reduceIte]
  · exact Nat.zero_le q
  · have hs := h (.inr (.sub 0 (.inr .deliver)))
      { sub := fun i => if i = 0 then { senderMsgs := some ⟨false, false⟩ }
          else { delivered := true }, recvCipher := some c0 }
    simp only [stringOTSim, StateT.run, simDeliverSub, hN, h0, h1, ↓reduceIte, ↓reduceDIte,
      Bool.or_self, Bool.false_eq_true, Option.isNone_some] at hs
    obtain ⟨ha, hb⟩ := le_of_extQB_status_bind hs ⟨false, true, false, false⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hall { senderMsgs := some ⟨false, false⟩ }, Bool.not_false, Bool.and_self] at hb
    have := two_le_of_extQB_query2 hb
    omega
  · by_cases hl : len κ = 0 <;> simp only [hl, ↓reduceIte]
    · have hs := h (.inr (.sub 0 (.inr .query))) {}
      simp only [stringOTSim, StateT.run, hN, h0, not_false_eq_true, decide_true, Bool.true_or,
        Bool.and_self, ↓reduceIte] at hs
      exact (le_of_extQB_status_bind hs ⟨false, false, false, false⟩).1
    · have hs := h (.inr (.sub 0 (.inr .deliver)))
        { sub := fun _ => { receiverChoice := some false }, sentCipher := some c0,
          rev0 := Finset.univ }
      simp only [stringOTSim, StateT.run, simDeliverSub, simDeliverSubCorruptRecv, hN, h0, h1,
        ↓reduceIte, ↓reduceDIte, Bool.or_self, Bool.false_eq_true] at hs
      obtain ⟨ha, hb⟩ := le_of_extQB_status_bind hs ⟨true, false, false, false⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StringOTSimState.rev_false,
        Finset.insert_eq_of_mem (Finset.mem_univ _), not_isSurjOn_univ hl] at hb
      have := three_le_of_extQB_extract_bind hb
      omega
  · have hs := h (.inr (.sub 0 (.inr .deliver)))
      { sub := fun i => if i = 0 then {} else { delivered := true }, recvCipher := some c0 }
    simp only [stringOTSim, StateT.run, simDeliverSub, hN, h0, h1, ↓reduceIte, ↓reduceDIte,
      Bool.or_self, Bool.false_eq_true] at hs
    obtain ⟨ha, hb⟩ := le_of_extQB_status_bind hs ⟨true, true, false, false⟩
    simp only [Bool.and_self, ↓reduceIte, hall {}, Option.isSome_some, Bool.not_false] at hb
    have := (le_of_extQB_query_bind hb (.inr .ack)).1
    omega

/-- Exact characterization of the per-activation external-query budget of the computable
word-state simulator `stringOTSimWord len κ C` across all `len`, `κ`, and `C`. -/
theorem stringOTSimWord_isExtQueryBounded_iff (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : ℕ) :
    (stringOTSimWord len κ C).IsExtQueryBounded q ↔ stringOTSimExtQueries (len κ) C ≤ q := by
  refine ⟨fun h => ?_, fun hq => (stringOTSimWord_extQB_le len κ C).mono hq⟩
  have hN := stringOTCount_pos len κ
  let c0 : StringOTCipher := ⟨[], [], [], []⟩
  let mkSub (st0 : OTState Bool) := (List.range (stringOTCount len κ)).map fun i =>
    (i, if i = 0 then st0 else { delivered := true })
  have hsub0 (st0 : OTState Bool) :
      ({ sub := mkSub st0, recvCipher := some c0 } : StringOTSimWordState).subAt 0 = st0 := by
    simp [StringOTSimWordState.subAt, mkSub, Cslib.ForMathlib.List.lookup_map_prodMk, hN]
  have hall (st0 : OTState Bool) :
      ({ sub := (0, { st0 with delivered := true }) :: mkSub st0, recvCipher := some c0 } :
        StringOTSimWordState).allDelivered (stringOTCount len κ) = true := by
    simp only [StringOTSimWordState.allDelivered, List.all_eq_true, List.mem_range]
    intro i hi
    by_cases hi0 : i = 0 <;> simp [StringOTSimWordState.subAt, List.lookup_cons_eq_ite, mkSub,
      Cslib.ForMathlib.List.lookup_map_prodMk, hi, hi0]
  dsimp only [stringOTSimExtQueries]
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h0, h1, ↓reduceIte]
  · exact Nat.zero_le q
  · have hs := h (.inr (.sub 0 (.inr .deliver)))
      { sub := mkSub { senderMsgs := some ⟨false, false⟩ }, recvCipher := some c0 }
    simp only [stringOTSimWord, simHandleWord, StateT.run, simDeliverSubWord, hsub0, hN, h0, h1,
      ↓reduceIte, Bool.or_self, Bool.false_eq_true, Option.isNone_some] at hs
    obtain ⟨ha, hb⟩ := le_of_extQB_status_bind hs ⟨false, true, false, false⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hall { senderMsgs := some ⟨false, false⟩ }, Bool.not_false, Bool.and_self,
      StringOTSimWordState.effectiveRecvCipher] at hb
    exact Nat.add_le_of_le_sub ha (two_le_of_extQB_query2 hb)
  · by_cases hl : len κ = 0 <;> simp only [hl, ↓reduceIte]
    · have hs := h (.inr (.sub 0 (.inr .query))) {}
      simp only [stringOTSimWord, simHandleWord, StateT.run, hN, h0, not_false_eq_true,
        decide_true, Bool.true_or, Bool.and_self, ↓reduceIte] at hs
      exact (le_of_extQB_status_bind hs ⟨false, false, false, false⟩).1
    · let rv := (List.range (stringOTCount len κ)).map fun i => (i, false)
      have hrv : revSet (2 * len κ + stringOTHashInput len κ) ((0, false) :: rv) = Finset.univ :=
        Finset.ext fun i => by
          by_cases hi : i.val = 0 <;> simp [mem_revSet, List.lookup_cons_eq_ite, rv,
            Cslib.ForMathlib.List.lookup_map_prodMk, i.isLt, hi]
      have hns : isSurjWord false (len κ) (stringOTHashInput len κ) [] ((0, false) :: rv) =
          false := Bool.eq_false_iff.mpr fun ht =>
        not_isSurjOn_univ hl _ (hrv ▸ (isSurjWord_eq_true_iff ..).mp ht)
      have hs := h (.inr (.sub 0 (.inr .deliver)))
        { sub := [(0, { receiverChoice := some false })], sentCipher := some c0, rev0 := rv }
      simp only [stringOTSimWord, simHandleWord, StateT.run, simDeliverSubWord,
        simDeliverSubCorruptRecvWord, simDeliverSubCorruptRecvSomeWord,
        simDeliverSubCorruptRecvNoneExtWord, StringOTSimWordState.subAt, List.lookup,
        beq_self_eq_true, ↓reduceIte, Option.getD_some, Option.elim, hN, h0, h1, Bool.or_self,
        Bool.false_eq_true] at hs
      obtain ⟨ha, hb⟩ := le_of_extQB_status_bind hs ⟨true, false, false, false⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StringOTSimWordState.revList,
        StringOTCipher.seed_false, c0, hns] at hb
      exact Nat.add_le_of_le_sub ha (three_le_of_extQB_extract_bind hb)
  · have hs := h (.inr (.sub 0 (.inr .deliver))) { sub := mkSub {}, recvCipher := some c0 }
    simp only [stringOTSimWord, simHandleWord, StateT.run, simDeliverSubWord, hsub0, hN, h0, h1,
      ↓reduceIte, Bool.or_self, Bool.false_eq_true] at hs
    obtain ⟨ha, hb⟩ := le_of_extQB_status_bind hs ⟨true, true, false, false⟩
    simp only [Bool.and_self, ↓reduceIte, hall {}, StringOTSimWordState.effectiveRecvCipher,
      Bool.false_eq_true, Option.isSome_some, Bool.not_false] at hb
    exact Nat.add_le_of_le_sub ha (le_of_extQB_query_bind hb (.inr .ack)).1

/-! ### 3. `stringOTSimWord` equivalence at sufficient fuel -/

/-- At sufficient fuel, computable `stringOTSimWord len` and `stringOTSim len` induce identical
`run` (hence timeout and `exec`) distributions against `fotFixedLen len` in `ucTypedPushSystem`. -/
theorem eval_run_stringOTSimWord_typedPush_eq (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) {bZ fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ (stringOTSimExtQueries (len κ) C) ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (stringOTSimExtQueries (len κ) C) ≤ fuel₂) :
    (run (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ)
        z fuel₁).eval =
      (run (ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) C Z κ)
        z fuel₂).eval := by
  rw [eval_run_ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ z hZ
      (stringOTSimWord_extQB_le len κ C) hfuel₁,
    eval_run_ucTypedPushSystem (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z hZ
      (stringOTSim_extQB_le len κ C) hfuel₂,
    eval_exec_stringOTSimWord_eq]

/-- General-adversary `compSim` counterpart of `eval_run_stringOTSimWord_typedPush_eq`. -/
theorem eval_run_compSim_stringOTSimWord_typedPush_eq {AdvQ AdvR : Type} (len : ℕ → ℕ)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ (tA * stringOTSimExtQueries (len κ) C) ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * stringOTSimExtQueries (len κ) C) ≤ fuel₂) :
    (run (ucTypedPushSystem (fotFixedLen len).toProtocol (compSim (stringOTSimWord len) A) C Z κ)
        z fuel₁).eval =
      (run (ucTypedPushSystem (fotFixedLen len).toProtocol (compSim (stringOTSim len) A) C Z κ)
        z fuel₂).eval := by
  rw [eval_run_ucTypedPushSystem (fotFixedLen len).toProtocol (compSim (stringOTSimWord len) A)
      C Z κ z hZ (hA.comp (stringOTSimWord_extQB_le len κ C)) hfuel₁,
    eval_run_ucTypedPushSystem (fotFixedLen len).toProtocol (compSim (stringOTSim len) A)
      C Z κ z hZ (hA.comp (stringOTSim_extQB_le len κ C)) hfuel₂,
    exec_compSim, exec_compSim, eval_exec_stringOTSimWord_eq]

end Cslib.Crypto.Protocols.UC.TypedPush

end
