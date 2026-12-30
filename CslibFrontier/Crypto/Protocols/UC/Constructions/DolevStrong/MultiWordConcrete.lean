/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMARealize
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Budgets, Bounds, and Separations for Multi-Word Dolev–Strong

Original library infrastructure (no cited theorem claimed; `#10521`, `#1212`) for multi-session,
multi-sender, word-state Dolev–Strong broadcast: `multiDSWordProtocol` (and
`UC.compose multiDSHybrid fMultiSyncSigWord.toProtocol`) with `multiDSWordSim` against
`fMultiBCWord`, and `multiDSWordProtocolOfEUFCMA` over `fMultiSyncNet` with
`multiDSWordSimOfEUFCMA`. Complements `DolevStrong.Concrete` (reusing `DSThresholdWithin`) without
duplicating `MultiWordState`, `MultiWordSim`, `MultiWordOfEUFCMA`, or `MultiWordOfEUFCMARealize`.

## Model and scope
Fixed-`n`, fixed-`t`, static-corruption, pull-based, monolithic-state UC port model with unbounded
local computation (`#6043`, `#11047`); no equivalence with ITM UC [Canetti2020] is claimed, and
`multiDSHybrid` omits the two-value relay cap and `O(n²)` bound of [DolevStrong1983], §4, Thm. 3.
`Machine.IsBounded`/`ucWithinCalls` charge `1` per external query and private coin;
`Machine.IsExtQueryBounded` charges external queries only. Because `multiDSWordSim` handles
`.inr (.inr _)` purely, `multiDSWordSimOfEUFCMA` stays `IsExtQueryBounded 2` (see
`isQueryBounded_multiDSWordSimOfEUFCMA` in `MultiWordOfEUFCMARealize`; `0` if `cap κ = 0` or
`C = Finset.univ`). `multiDSWordOfEUFCMA_indistinguishableWithin_of_eufCma_of_reduction_within` is a
conditional algebraic transfer helper (`#5285`, **not** a standalone computational theorem) assuming
forger-class admissibility of `multiSyncSigForger`; see `multiDSWordOfEUFCMA_close_of_card_le` and
`multiDSWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le` for asymptotic oracle-PPT bounds.
`not_multiDSWordOfEUFCMA_indistinguishableWithin_ucWithinCalls` refutes `ucWithinCalls` for every
`WordSignatureScheme` at `n = 2, t = 1` (`0 < cap κ`, `1 ≤ msgCap κ`, `10 ≤ qZ`), so the forger
predicate must restrict local computation rather than query count alone.

## Main definitions
* `multiDSEquivTest`: computable corrupt-sender equivocation test (even at `msgCap κ = 0`).
* `multiDSSigForgeTest`: computable `10`-call forgery-injection test at `n = 2, t = 1, C = {0}`.

## Main results
In `Cslib.Crypto.Protocols.UC.DolevStrong`:
* **Budgets:** `multiDSHybrid_isBounded`, `multiDSHybrid_isBounded_zero`,
  `not_isExtQueryBounded_one_multiDSHybrid`,
  `compose_multiDSHybrid_fMultiSyncSigWord_isBounded_zero`, `multiDSWordSim_isBounded_zero`,
  `not_isExtQueryBounded_one_multiDSWordSim`, `multiDSWordSimOfEUFCMA_isExtQueryBounded_zero`,
  `not_isExtQueryBounded_one_multiDSWordSimOfEUFCMA` (complementing
  `isQueryBounded_multiDSWordSimOfEUFCMA` in `MultiWordOfEUFCMARealize`).
* **Hybrid realization:** `multiDSWord_indistinguishableWithin_dummy_of_card_le`,
  `multiDSWord_indistinguishableWithin_of_card_le`,
  `multiDSWord_compose_indistinguishableWithin_of_card_le`,
  `multiDSWord_indistinguishableWithin_dummy`, `multiDSWord_indistinguishableWithin`,
  `eval_exec_multiDSWordProtocol_eq_ideal_of_cap_zero`,
  `multiDSWord_indistinguishableWithin_of_cap_zero`.
* **EUF-CMA:** `multiDSWordOfEUFCMA_empty_or_univ_indistinguishableWithin`,
  `multiDSWordOfEUFCMA_indistinguishableWithin_of_eufCma_of_reduction_within`.
* **Separations:** `multiDSEquivTest_ucWithinCalls`,
  `ucDummyGame_multiDSWord_equivTest_eq_pure_true`, `ucGame_fMultiBCWord_equivTest_eq_pure_false`,
  `not_multiDSWord_indistinguishableWithin_ucWithinCalls_of_lt_card`,
  `multiDSSigForgeTest_ucWithinCalls`, `ucDummyGame_multiDSWordOfEUFCMA_forgeTest_eq_pure_true`,
  `ucGame_fMultiBCWord_forgeTest_eq_pure_false`,
  `not_multiDSWordOfEUFCMA_indistinguishableWithin_ucWithinCalls`.

## References
* [R. Canetti, *Universally Composable Security*][Canetti2020]: Sections 3.2 and 4.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983].
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988].
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc)
open OracleComp (IsCostBounded isCostBounded_map_iff)
open scoped ENNReal NNReal

private abbrev DSIn (n : ℕ) := MultiBCInput n
private abbrev DSOut := BroadcastOutput (List Bool)
private abbrev DSAdvQ (n : ℕ) := RoutedNetQ n (DSIn n) (MultiDSFullNetQ n)
private abbrev DSAdvR (n : ℕ) := RoutedNetR DSOut (DSFullNetR n (List Bool))
private abbrev DSSigAdvQ (n : ℕ) := RoutedNetQ n (DSIn n) (MultiDSSigFullNetQ n)
private abbrev DSSigAdvR (n : ℕ) := RoutedNetR DSOut (DSSigFullNetR n)
private abbrev cap0 (_ : ℕ) : ℕ := 0
private abbrev cap1 (_ : ℕ) : ℕ := 1
private abbrev MSim (n : ℕ) (AdvQ AdvR : Type) :=
  ExecAdversary n (DSIn n) DSOut (MultiBCBackQ n) (BroadcastBackR n (List Bool)) AdvQ AdvR
private noncomputable abbrev mEval {ι α : Type} {E : ι → Type} (M : Machine OracleSpec.empty E)
    (p : ProbOracleComp E α) (s : M.State) := Machine.closeEval (M.runFrom p s)
private abbrev mSupp {ι α : Type} {E : ι → Type} (M : Machine OracleSpec.empty E)
    (p : ProbOracleComp E α) (s : M.State) (y : α × M.State) : Prop := y ∈ (mEval M p s).support

private noncomputable abbrev IdealM {n : ℕ} {AdvQ AdvR : Type} (cap msgCap : ℕ → ℕ)
    (Sim : MSim n AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n)) :=
  execMachine (fMultiBCWord n cap msgCap).toProtocol Sim κ C

/-! ### Private query-count, support, and execution helpers -/

private theorem not_guard_of_zero_or_univ {n c sid : ℕ} {C : Finset (Fin n)} {i : Fin n}
    (h : c = 0 ∨ C = Finset.univ) : ¬ (sid < c ∧ i ∉ C) := fun ⟨hs, hi⟩ =>
  h.elim (fun hc => Nat.not_lt_zero sid (hc ▸ hs)) (fun hu => hi (hu ▸ Finset.mem_univ i))
private theorem mSupp_pure {ι α : Type} {E : ι → Type} (M : Machine OracleSpec.empty E) {a : α}
    {s y} (hy : mSupp M (pure a) s y) : y = (a, s) := (PMF.mem_support_pure_iff _ _).mp
  (by simpa only [mSupp, mEval, Machine.runFrom_pure, Machine.closeEval_pure] using hy)
private theorem mSupp_eq {ι α : Type} {E : ι → Type} {M : Machine OracleSpec.empty E}
    {p : ProbOracleComp E α} {s y a} (h : mEval M p s = PMF.pure a) (hy : mSupp M p s y) :
    y = a := (PMF.mem_support_pure_iff _ _).mp (by rwa [mSupp, h] at hy)
private theorem ext_le_total {ι α : Type} {S : ι → Type} {p : ProbOracleComp S α} {b : ℕ}
    (h : OracleComp.IsQueryBounded p b) : ProbOracleComp.IsQueryBounded p b :=
  h.of_le fun c => Sum.casesOn c (fun _ => Nat.zero_le 1) (fun _ => le_rfl)
private theorem qb_pquery {ι α : Type} {S : ι → Type} {q : ι} {k : S q → ProbOracleComp S α}
    {b : ℕ} (hk : ∀ r, OracleComp.IsQueryBounded (k r) b) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (1 + b) :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)).bind hk
private theorem foldr_seq_qb {α β ι : Type} {E : ι → Type} (f : α → ProbOracleComp E β) (c : ℕ)
    (hf : ∀ a, OracleComp.IsQueryBounded (f a) c) : ∀ l : List α,
    OracleComp.IsQueryBounded (l.foldr (fun a r => f a >>= fun _ => r) (pure ())) (l.length * c)
  | [] => by simpa using IsCostBounded.pure (cost := fun _ => 1) () 0
  | a :: l => ((hf a).bind fun _ => foldr_seq_qb f c hf l).mono (by simp [Nat.succ_mul, add_comm])
private theorem support_bind {ι α β : Type} {E : ι → Type} (M : Machine OracleSpec.empty E)
    {p : ProbOracleComp E α} {k : α → ProbOracleComp E β} {s y} (hy : mSupp M (p >>= k) s y) :
    ∃ x, mSupp M p s x ∧ mSupp M (k x.1) x.2 y := by
  rwa [mSupp, mEval, Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
private theorem mem_support_eval_run {ι α : Type} {E : ι → Type} (M : Machine OracleSpec.empty E)
    {prog : ProbOracleComp E α} {b : α} (hb : b ∈ (M.run prog).eval.support) :
    ∃ s₀ ∈ M.init.eval.support, ∃ s', mSupp M prog s₀ (b, s') := by
  rw [Machine.eval_run_eq_bind_closeEval] at hb
  supp_cases hb with ⟨s₀, hi, ⟨_, s'⟩, hy, rfl⟩
  exact ⟨s₀, hi, s', hy⟩
private theorem mem_support_foldr_seq {ι α β : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (f : α → ProbOracleComp E β) (P : List α → M.State → Prop)
    (hstep : ∀ a r s, P (a :: r) s → ∀ y, mSupp M (f a) s y → P r y.2) :
    ∀ l s, P l s → ∀ y, mSupp M (l.foldr (fun a rest => f a >>= fun _ => rest) (pure ())) s y →
      P [] y.2
  | [], _, hs, _, hy => mSupp_pure M hy ▸ hs
  | a :: r, s, hs, y, hy =>
    let ⟨x, hx, hr⟩ := support_bind M hy
    mem_support_foldr_seq M f P hstep r x.2 (hstep a r s hs x hx) y hr
private theorem runFrom_eq_of_pure_step {ι α : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (s₁ : M₁.State) (s₂ : M₂.State)
    (hstep : ∀ q, ∃ r : E q,
      (M₁.handle q).run s₁ = pure (r, s₁) ∧ (M₂.handle q).run s₂ = pure (r, s₂))
    (prog : ProbOracleComp E α) :
    M₁.runFrom prog s₁ >>= (fun p => pure p.1) = M₂.runFrom prog s₂ >>= (fun p => pure p.1) := by
  refine Machine.runFrom_intertwine M₁ M₂ (fun _ => True) (fun a b => a = s₁ ∧ b = s₂) prog
    (.of_forall (fun q => by cases q <;> trivial) _) s₁ s₂ ⟨rfl, rfl⟩
    (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) fun q _ _ _ _ _ heq hcont => ?_
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨r, h1, h2⟩ := hstep q
  simpa only [h1, h2, pure_bind] using hcont r _ _ ⟨rfl, rfl⟩

/-! ### Concrete call and external-query budgets and sharp lower bounds -/

/-- Each `multiDSHybrid` activation makes at most `2` calls (`readInbox`, optional `sendRound`). -/
theorem multiDSHybrid_isBounded (n t : ℕ) (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (multiDSHybrid n t cap msgCap κ C).IsBounded 2 := by
  refine ⟨.pure [] 2, fun q tbl => ?_⟩
  rcases q with ⟨_, _, x⟩ | ⟨k, ⟨i⟩⟩ <;> dsimp only [multiDSHybrid, StateT.run] <;>
    split_ifs <;> try exact .pure _ 2
  · cases x <;> exact .pure _ 2
  · refine .liftBind (cost := fun _ => 1) _ _ 1 fun res? => ?_
    rcases res? with _ | (⟨r, inbox⟩ | _) <;> dsimp only <;> try exact .pure _ 1
    cases (dsRoundCompute k.sender t i r inbox ((tbl.lookup k).getD {})).2
    · exact .pure _ 1
    · exact .liftBind (cost := fun _ => 1) _ _ 0 fun _ => .pure _ 0

/-- At `cap κ = 0 ∨ C = Finset.univ` (including `n = 0`), `multiDSHybrid` drops to `0` calls. -/
theorem multiDSHybrid_isBounded_zero (n t : ℕ) (cap msgCap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin n)}
    (h : cap κ = 0 ∨ C = Finset.univ) : (multiDSHybrid n t cap msgCap κ C).IsBounded 0 := by
  refine ⟨.pure [] 0, fun q _ => ?_⟩
  rcases q with ⟨_, _, _⟩ | ⟨_, ⟨_⟩⟩ <;> dsimp only [multiDSHybrid, StateT.run]
  · rw [ite_eq_right fun hg => not_guard_of_zero_or_univ h ⟨hg.2.1, hg.1⟩]
    exact .pure _ 0
  · rw [ite_eq_right (not_guard_of_zero_or_univ h)]
    exact .pure _ 0

/-- Tightness at `0 < cap κ`, `C ≠ Finset.univ`: `multiDSHybrid` is not `IsExtQueryBounded 1`. -/
theorem not_isExtQueryBounded_one_multiDSHybrid (n t : ℕ) (cap msgCap : ℕ → ℕ) (κ : ℕ)
    {C : Finset (Fin n)} (hcap : 0 < cap κ) (hC : C ≠ Finset.univ) :
    ¬ (multiDSHybrid n t cap msgCap κ C).IsExtQueryBounded 1 := fun hb => by
  obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hC)
  have hq := hb (.inr (⟨0, i⟩, .stepParty i)) [(⟨0, i⟩, { senderInput := some [] })]
  simp only [multiDSHybrid, StateT.run, hcap, hi, not_false_eq_true, and_self, ↓reduceIte,
    ProbOracleComp.query] at hq
  have hc := (IsCostBounded.liftBind_iff.mp hq).2 (some (.inbox 0 ∅))
  simp only [Pure.pure, PFunctor.FreeM.bind, Sum.elim_inr, Nat.sub_self, List.lookup_cons_self,
    Option.getD_some, dsRoundCompute, ne_eq, not_true_eq_false, Nat.not_lt_zero, or_self,
    ↓reduceIte] at hc
  exact Nat.not_succ_le_zero 0 (IsCostBounded.liftBind_iff.mp hc).1

/-- Composing `multiDSHybrid` with `fMultiSyncSigWord` is `0`-bounded (no calls or coins). -/
theorem compose_multiDSHybrid_fMultiSyncSigWord_isBounded_zero (n t rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (UC.compose (multiDSHybrid n t cap msgCap)
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol κ C).IsBounded 0 := by
  have hF := isBounded_routeCorrupt C (by
    simpa only [Polynomial.eval_zero] using fMultiSyncSigWord_polyBounded n rounds cap msgCap κ C)
  have hq0 : ∀ {β : Type} {S : β → Type} (q' : β),
      IsCostBounded (Sum.elim (fun _ => 1) fun _ => 0) (ProbOracleComp.query (spec := S) q') 0 :=
    fun _ => IsCostBounded.query (cost := Sum.elim (fun _ => 1) fun _ => 0) _
  refine ⟨.pure _ 0, fun q ⟨sH, sF⟩ => (isCostBounded_map_iff _ _ _).mpr
    (IsCostBounded.run_interpret (cost := Sum.elim (fun _ => 1) fun _ => 0) (cost' := fun _ => 1)
      (Sum.rec (fun _ _ => (IsCostBounded.query (cost := fun _ => 1) _).bind_pure) hF.2) ?_ sF)⟩
  rcases q with ⟨_, _, x⟩ | (⟨k, ⟨i⟩⟩ | sq)
  · dsimp only [hybridWrap, multiDSHybrid, StateT.run]
    split_ifs <;> try exact .pure _ 0
    cases x <;> exact .pure _ 0
  · refine (hybridWrap_handle_inr_inl (M := multiDSHybrid n t cap msgCap κ C) _ sH).symm ▸
      (isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [multiDSHybrid, StateT.run]
    split_ifs <;> try exact .pure _ 0
    rw [liftParty_bind, liftParty_query]
    refine (hq0 _).bind_zero_left fun r? => ?_
    rcases r? with _ | (⟨r, inbox⟩ | _) <;> dsimp only <;> try exact .pure _ 0
    cases (dsRoundCompute k.sender t i r inbox ((sH.lookup k).getD {})).2
    · exact .pure _ 0
    · exact liftParty_bind .. ▸ liftParty_query .. ▸ (hq0 _).bind_zero_left fun _ => .pure _ 0
  · exact (hybridWrap_handle_inr_inr (M := multiDSHybrid n t cap msgCap κ C) sq sH).symm ▸
      (isCostBounded_map_iff _ _ _).mpr (hq0 (Sum.inr sq))

private theorem multiDSWordSim_inr_inr_zero {n t : ℕ} (cap msgCap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (subQ : RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigBackQ n))
    (tbl : MultiDSWordSimState n) : OracleComp.IsQueryBounded
      (((multiDSWordSim n t cap msgCap κ C).handle (.inr (.inr subQ))).run tbl) 0 := by
  dsimp only [multiDSWordSim, StateT.run]
  split_ifs <;> try exact .pure _ 0
  rcases subQ with ⟨_, _, _⟩ | ⟨_, _⟩ <;> simp only [multiDSFullNetQEquiv, Equiv.coe_fn_mk,
    dsWordSim, ProbOracleComp.simulate_pure, map_pure] <;> exact .pure _ 0

/-- At `cap κ = 0 ∨ C = Finset.univ` (including `n = 0`), `multiDSWordSim` drops to `0` calls. -/
theorem multiDSWordSim_isBounded_zero (n t : ℕ) (cap msgCap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin n)}
    (h : cap κ = 0 ∨ C = Finset.univ) : (multiDSWordSim n t cap msgCap κ C).IsBounded 0 := by
  refine ⟨.pure [] 0, fun q tbl => ?_⟩
  rcases q with _ | (⟨_, ⟨_⟩⟩ | subQ)
  · exact .pure _ 0
  · dsimp only [multiDSWordSim, StateT.run]
    rw [ite_eq_right (by simpa only [multiDSNetQFits, decide_eq_true_eq] using
      not_guard_of_zero_or_univ h)]
    exact .pure _ 0
  · exact multiDSWordSim_inr_inr_zero cap msgCap κ C subQ tbl

/-- At `0 < cap κ`, `C ≠ Finset.univ`, `multiDSWordSim` is not `IsExtQueryBounded 1`. -/
theorem not_isExtQueryBounded_one_multiDSWordSim (n t : ℕ) (cap msgCap : ℕ → ℕ) (κ : ℕ)
    {C : Finset (Fin n)} (hcap : 0 < cap κ) (hC : C ≠ Finset.univ) :
    ¬ (multiDSWordSim n t cap msgCap κ C).IsExtQueryBounded 1 := fun hb => by
  obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hC)
  have hq := hb (.inr (.inl (⟨0, i⟩, .stepParty i))) []
  simp only [multiDSWordSim, StateT.run, multiDSNetQFits, hcap, hi, not_false_eq_true, and_self,
    decide_true, ↓reduceIte, multiDSFullNetQEquiv, Equiv.coe_fn_mk, multiDSSimGetSession,
    List.lookup_nil, Option.getD_none, multiDSSimInitSession, DSWordSimState.equivWordState,
    Equiv.coe_fn_symm_mk, multiDSInitSession, dsWordSim, queryNet, ProbOracleComp.simulate_bind,
    isCostBounded_map_iff, ProbOracleComp.query] at hq
  have hc := (IsCostBounded.liftBind_iff.mp hq).2 (.inr (.status (some []) none ∅))
  simp only [Pure.pure, Sum.elim_inr, Nat.sub_self] at hc
  exact Nat.not_succ_le_zero 0 (IsCostBounded.liftBind_iff.mp hc).1

/-- At `cap κ = 0 ∨ C = Finset.univ`, `multiDSWordSimOfEUFCMA` makes `0` external queries. -/
theorem multiDSWordSimOfEUFCMA_isExtQueryBounded_zero (S : WordSignatureScheme) (n t : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin n)} (h : cap κ = 0 ∨ C = Finset.univ) :
    (multiDSWordSimOfEUFCMA S n t cap msgCap κ C).IsExtQueryBounded 0 := fun q s =>
  isCostBounded_multiDSWordSimOfEUFCMA_of_step (cost := fun _ => 1) (g := fun _ => 0)
    (fun u st => (multiDSWordSim_isBounded_zero n t cap msgCap κ h).isExtQueryBounded
      (.inr (.inl u)) st) q s fun _ _ => le_rfl

/-- Tightness at `0 < cap κ`, `C ≠ Finset.univ`: not `IsExtQueryBounded 1`. -/
theorem not_isExtQueryBounded_one_multiDSWordSimOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin n)} (hcap : 0 < cap κ) (hC : C ≠ Finset.univ) :
    ¬ (multiDSWordSimOfEUFCMA S n t cap msgCap κ C).IsExtQueryBounded 1 := fun hb =>
  not_isExtQueryBounded_one_multiDSWordSim n t cap msgCap κ hcap hC <| by
    let stS : MultiSyncSigSimState S n κ :=
      { keys := ⟨fun _ => ⟨[], []⟩, fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩ }
    rintro (_ | (dq | subQ)) tbl
    · exact .pure _ 1
    · have h : ProbOracleComp.IsQueryBounded (Equiv.prodAssoc _ _ _ <$> (multiDSWordSim n t cap
        msgCap κ C).runFrom ((fun a => (outerReply a, stS)) <$> queryNet (.inr (.inl dq))) tbl) 1 :=
        hb (.inr (.inl dq)) (stS, tbl)
      uc_norm [queryNet, isCostBounded_map_iff] at h
      exact h
    · exact (ext_le_total (multiDSWordSim_inr_inr_zero cap msgCap κ C subQ tbl)).mono (by decide)

/-! ### Exact `0`-error hybrid-model concrete `Game.IndistinguishableWithin` realization -/

/-- Zero-error dummy realization of `fMultiBCWord` by `multiDSWordProtocol` under `t`. -/
theorem multiDSWord_indistinguishableWithin_dummy_of_card_le {n : ℕ} (t : ℕ) (cap msgCap : ℕ → ℕ)
    {Resource : Type*} : Game.IndistinguishableWithin (ucDummyGame (multiDSWordProtocol n t cap
      msgCap)) (ucGame (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap))
      (DSThresholdWithin (n := n) (Resource := Resource) t) (fun _ _ => 0) :=
  fun κ _ test hC => by simp only [ucDummyGame, ucGame, eval_exec_multiDSWordProtocol_eq_ideal t
    cap msgCap test.corrupted hC test.env κ test.aux, Game.advantage_self, le_rfl]

/-- Zero-error realization of `fMultiBCWord` by `multiDSWordProtocol` under threshold `t`. -/
theorem multiDSWord_indistinguishableWithin_of_card_le {n : ℕ} (t : ℕ) (cap msgCap : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) AdvQ AdvR) {Resource : Type*} :
    Game.IndistinguishableWithin (ucGame (multiDSWordProtocol n t cap msgCap) A)
      (ucGame (fMultiBCWord n cap msgCap).toProtocol (compSim (multiDSWordSim n t cap msgCap) A))
      (DSThresholdWithin (n := n) (Resource := Resource) t) (fun _ _ => 0) :=
  compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A (fun _ _ _ h => h)
    (multiDSWord_indistinguishableWithin_dummy_of_card_le t cap msgCap)

/-- Zero-error realization stated for `UC.compose multiDSHybrid fMultiSyncSigWord.toProtocol`. -/
theorem multiDSWord_compose_indistinguishableWithin_of_card_le {n : ℕ} (t : ℕ) (cap msgCap : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) AdvQ AdvR) {Resource : Type*} :
    Game.IndistinguishableWithin (ucGame (UC.compose (multiDSHybrid n t cap msgCap)
        (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol) A)
      (ucGame (fMultiBCWord n cap msgCap).toProtocol (compSim (multiDSWordSim n t cap msgCap) A))
      (DSThresholdWithin (n := n) (Resource := Resource) t) (fun _ _ => 0) :=
  fun κ r test hC => by
    simp only [ucGame, ← exec_multiDSWordProtocol_eq_compose t cap msgCap A]
    exact multiDSWord_indistinguishableWithin_of_card_le t cap msgCap A κ r test hC

/-- Dishonest-majority (`t = n - 1`) `0`-error dummy realization across all `C` and `Within`. -/
theorem multiDSWord_indistinguishableWithin_dummy {n : ℕ} (cap msgCap : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) → Prop} :
    Game.IndistinguishableWithin (ucDummyGame (multiDSWordProtocol n (n - 1) cap msgCap))
      (ucGame (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n (n - 1) cap msgCap))
      Within (fun _ _ => 0) :=
  fun κ _ test _ => multiDSWord_indistinguishableWithin_dummy_of_card_le (n - 1) cap msgCap κ ()
    test (card_le_pred_or_eq_univ test.corrupted)

/-- Dishonest-majority (`t = n - 1`) `0`-error realization across all `C`, `A`, and `Within`. -/
theorem multiDSWord_indistinguishableWithin {n : ℕ} (cap msgCap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) AdvQ AdvR) {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (MultiBCInput n) (BroadcastOutput (List Bool))
      AdvQ AdvR → Prop} :
    Game.IndistinguishableWithin (ucGame (multiDSWordProtocol n (n - 1) cap msgCap) A)
      (ucGame (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n (n - 1) cap msgCap) A)) Within (fun _ _ => 0) :=
  fun κ _ test _ => multiDSWord_indistinguishableWithin_of_card_le (n - 1) cap msgCap A κ () test
    (card_le_pred_or_eq_univ test.corrupted)

/-- At `cap κ = 0`, `multiDSWordProtocol` matches `fMultiBCWord` for every `C`. -/
theorem eval_exec_multiDSWordProtocol_eq_ideal_of_cap_zero {n : ℕ} (t : ℕ) (cap msgCap : ℕ → ℕ)
    (C : Finset (Fin n)) (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    {κ : ℕ} (hcap : cap κ = 0) (z : List Bool) :
    (exec (multiDSWordProtocol n t cap msgCap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap)
        C Z κ z).eval := by
  let MR := corruptRouter C (multiDSWordProtocol n t cap msgCap κ C)
  let MI := execMachine (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap) κ C
  have hrun := runFrom_eq_of_pure_step MR MI [] ([], MultiBCState.init 0 (msgCap κ) C) ?_ (Z κ z)
  · refine congrArg ProbComp.eval
      ((exec_dummyAdversary ..).trans (congrArg Machine.closeProgram ?_))
    dsimp only [exec, Machine.link, Machine.run, execMachine, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, multiDSWordProtocol, multiDSWordSim,
      IdealFunctionality.toProtocol, fMultiBCWord]
    simp only [hcap, pure_bind, ProbOracleComp.sample_pure]
    exact ((map_eq_pure_bind _ _).trans hrun).trans (map_eq_pure_bind _ _).symm
  · rintro (⟨i, _, _⟩ | ⟨i, _, _⟩ | nq)
    · by_cases hi : i ∈ C
      · exact ⟨none, congrArg (StateT.run · _) (corruptRouter_handle_inl_of_mem C _ hi _),
          by uc_norm! [MI, execMachine_handle_inl_of_mem _ _ κ C hi]⟩
      · exact ⟨none, (congrArg (StateT.run · [])
            (corruptRouter_handle_inl_of_notMem C _ hi _)).trans (by
              simp only [multiDSWordProtocol, StateT.run, multiDSWordStep, hcap, Nat.not_lt_zero,
                false_and, and_false, ↓reduceIte]
              rfl),
          by uc_norm! [MI, execMachine_handle_inl_of_notMem _ _ κ C hi,
            IdealFunctionality.toProtocol, fMultiBCWord, MultiBCState.onInput, MultiBCState.init]⟩
    · refine ⟨.inl none, ?_, by uc_norm! [MI, execMachine_handle_inr, multiDSWordSim]⟩
      by_cases hi : i ∈ C
      · refine (congrArg (StateT.run · []) (corruptRouter_handle_inr_inl_of_mem C _ hi _)).trans ?_
        simp only [Functor.map, StateT.map, StateT.run, multiDSWordProtocol, multiDSWordStep, hcap,
          Nat.not_lt_zero, false_and, and_false, ↓reduceIte, pure_bind]
        rfl
      · exact congrArg (StateT.run · _) (corruptRouter_handle_inr_inl_of_notMem C _ hi _)
    · have hnf : multiDSNetQFits C (cap κ) (msgCap κ) nq = false := by
        rcases nq with ⟨_, ⟨_⟩⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> simp [multiDSNetQFits, hcap]
      exact ⟨.inr (multiDSNetReject nq),
        by uc_norm! [MR, corruptRouter_handle_inr_inr, multiDSWordProtocol, multiDSWordStep, hnf],
        by uc_norm! [MI, execMachine_handle_inr, multiDSWordSim, hnf]⟩

/-- Zero-error realization at `cap κ = 0`, across all `t`, `C`, and `A`. -/
theorem multiDSWord_indistinguishableWithin_of_cap_zero {n : ℕ} (t : ℕ) (cap msgCap : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) AdvQ AdvR) {Resource : Type*} :
    Game.IndistinguishableWithin (ucGame (multiDSWordProtocol n t cap msgCap) A)
      (ucGame (fMultiBCWord n cap msgCap).toProtocol (compSim (multiDSWordSim n t cap msgCap) A))
      (fun κ (_ : Resource) _ => cap κ = 0) (fun _ _ => 0) :=
  compSim_indistinguishableWithin_of_transfer (WithinSub := fun κ (_ : Resource) _ => cap κ = 0)
    (mapRes := fun _ r => r) A (fun _ _ _ h => h) fun κ _ test hcap => by
      simp only [ucDummyGame, ucGame, eval_exec_multiDSWordProtocol_eq_ideal_of_cap_zero t cap
        msgCap test.corrupted test.env hcap test.aux, Game.advantage_self, le_rfl]

/-! ### Concrete EUF-CMA `Game.IndistinguishableWithin` endpoints and conditional transfer -/

/-- Unconditional `0`-error realization of `fMultiBCWord` by `multiDSWordProtocolOfEUFCMA` at
`C = ∅ ∨ C = Finset.univ` (including `n = 0`), for every `S` without `S.EUFCMA`. -/
theorem multiDSWordOfEUFCMA_empty_or_univ_indistinguishableWithin {n : ℕ}
    (S : WordSignatureScheme) (t : ℕ) (cap msgCap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR) {Resource : Type*} :
    Game.IndistinguishableWithin (ucGame (multiDSWordProtocolOfEUFCMA S n t cap msgCap) A)
      (ucGame (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A))
      (fun _ (_ : Resource) test => test.corrupted = ∅ ∨ test.corrupted = Finset.univ)
      (fun _ _ => 0) := by
  rintro κ _ ⟨_, _, _⟩ (rfl | rfl)
  · simp only [ucGame, eval_exec_multiDSWordProtocolOfEUFCMA_of_empty, Game.advantage_self, le_rfl]
  · simp only [ucGame, eval_exec_multiDSWordProtocolOfEUFCMA_of_univ, Game.advantage_self, le_rfl]

/-- **Conditional algebraic transfer helper (`#5285`, not a standalone computational theorem):**
given `WithinSig`-admissibility `hMap` of `multiSyncSigForger`, lifts `Game.SuccWithin` on
`S.eufCmaGame` with factor `n - 1` (`C = ∅`, `C = Finset.univ`, and `cap κ = 0` discharged at `0`
error). See `multiDSWordOfEUFCMA_close_of_card_le` and
`multiDSWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le` for asymptotic oracle-PPT bounds. -/
theorem multiDSWordOfEUFCMA_indistinguishableWithin_of_eufCma_of_reduction_within {n : ℕ}
    {AdvQ AdvR : Type} {UCRes SigRes : Type*} (S : WordSignatureScheme) (t : ℕ)
    (cap msgCap : ℕ → ℕ) (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    {WithinUC : ℕ → UCRes → UCTest n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR →
      Prop} {WithinSig : ℕ → SigRes → Forger → Prop} {εSig : ℕ → SigRes → ℝ≥0}
    (mapRes : ℕ → UCRes → SigRes)
    (hEuf : Game.SuccWithin (fun F κ => (S.eufCmaGame F κ).eval) WithinSig εSig)
    (hMap : ∀ κ r test, WithinUC κ r test → 0 < cap κ → test.corrupted.card ≤ t →
      test.corrupted.Nonempty → test.corrupted ≠ Finset.univ →
      WithinSig κ (mapRes κ r) (multiSyncSigForger S n (t + 1) cap msgCap test.corrupted
        (absorbHybrid test.corrupted (multiDSHybrid n t cap msgCap)
          (absorbAdversary test.corrupted A test.env)) (fun _ => pure test.aux))) :
    Game.IndistinguishableWithin (ucGame (multiDSWordProtocolOfEUFCMA S n t cap msgCap) A)
      (ucGame (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A))
      (fun κ r test => DSThresholdWithin t κ r test ∧ WithinUC κ r test)
      (fun κ r => ((n - 1 : ℕ) : ℝ≥0) * εSig κ (mapRes κ r)) := by
  rintro κ r ⟨C, Z, z⟩ ⟨hC, hw⟩
  by_cases hCU : C = ∅ ∨ C = Finset.univ
  · exact (multiDSWordOfEUFCMA_empty_or_univ_indistinguishableWithin S t cap msgCap A κ ()
      ⟨C, Z, z⟩ hCU).trans zero_le
  by_cases hcap : cap κ = 0
  · have hstep : ∀ keys, multiSyncSigRealStep S (t + 1) 0 (msgCap κ) C keys =
        multiSyncSigIdealStep S (t + 1) 0 (msgCap κ) C keys := fun _ => by
      funext q _
      rcases q with ⟨_, _, _⟩ | _ | (⟨_, ⟨_⟩⟩ | ⟨_, _, _⟩ | ⟨_, _⟩) <;>
        simp [multiSyncSigRealStep, multiSyncSigIdealStep, multiSyncSigLiftJointStep,
          multiSyncSigNetQFits]
    simp only [ucGame, exec_multiDSWordProtocolOfEUFCMA_eq,
      eval_exec_fMultiBCWord_multiDSWordSimOfEUFCMA_eq S t cap msgCap A C hC,
      eval_exec_multiSyncSigReal_eq_joint, eval_exec_multiSyncSigIdeal_eq_joint, hcap, hstep,
      Game.advantage_self, zero_le]
  have hne : C.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h => hCU (.inl h)
  have hnu : C ≠ Finset.univ := fun h => hCU (.inr h)
  exact (ucAdvantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le S t cap msgCap A C hC Z κ
    z).trans (mul_le_mul' (Nat.cast_le.mpr (Nat.sub_le_sub_left hne.card_pos n))
      (hEuf κ (mapRes κ r) _ (hMap κ r ⟨C, Z, z⟩ hw (Nat.pos_of_ne_zero hcap)
        (hC.resolve_right hnu) hne hnu)))

/-! ### Sharp concrete separations -/

private theorem multiBCStepRel_runFrom {n : ℕ} {α AdvQ AdvR : Type} (cap msgCap : ℕ → ℕ)
    (Sim : MSim n AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n)) (k : MultiBCSid n)
    (prog : ProbOracleComp (execSpec n (DSIn n) DSOut AdvQ AdvR) α)
    {s : (IdealM cap msgCap Sim κ C).State} {y} (hy : mSupp (IdealM cap msgCap Sim κ C) prog s y) :
    BroadcastStepRel (s.2.getSession k) (y.2.2.getSession k) := by
  refine execMachine_invariant_of_mem_support_runFrom (fMultiBCWord n cap msgCap).toProtocol Sim
    κ C (fun s₁ s₂ => BroadcastStepRel (s₁.getSession k) (s₂.getSession k))
    (fun _ => SubmitLatchRel.refl _ _ _ _) SubmitLatchRel.trans ?_ prog s hy
  rintro (⟨i, k', x⟩ | ⟨k', bq⟩) s' _ hr <;> rw [Machine.mem_support_closeEval_pure.mp hr]
  · rw [MultiBCState.getSession_onInput i k' k x s']
    split_ifs with hg <;> try exact SubmitLatchRel.refl _ _ _ _
    exact hg.2.2 ▸ broadcastStepRel_onInput k'.sender i x (MultiBCState.getSession s' k')
  · rw [MultiBCState.getSession_onBackdoor k' k bq s']
    split_ifs with hg <;> try exact SubmitLatchRel.refl _ _ _ _
    exact hg.2.2 ▸ broadcastStepRel_onBackdoor bq _
private theorem multiBC_poll_some {n : ℕ} {AdvQ AdvR : Type} (cap msgCap : ℕ → ℕ)
    (Sim : MSim n AdvQ AdvR) (κ : ℕ) {C : Finset (Fin n)} {i : Fin n}
    (k : MultiBCSid n) {s : (IdealM cap msgCap Sim κ C).State} {out s'}
    (hy : mSupp (IdealM cap msgCap Sim κ C) (queryParty i (k, .poll)) s (some out, s')) :
    (∃ v, (s.2.getSession k).outcome = some v ∧ out = .delivered v) ∧
      s'.2.getSession k = s.2.getSession k := by
  by_cases hi : i ∈ C
  · exact absurd (mem_support_execMachine_queryParty_of_mem hi hy).1 (Option.some_ne_none out)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (mSupp_eq ((congrArg Machine.closeEval (Machine.runFrom_query
      (IdealM cap msgCap Sim κ C) (.inl (i, (k, .poll))) s)).trans
    ((closeEval_execMachine_ideal_inl_of_notMem (fMultiBCWord n cap msgCap) Sim κ hi (k, .poll)
      s).trans (by
        simp only [fMultiBCWord, StateT.run, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
          Function.comp_def]
        rfl))) hy)
  dsimp only [MultiBCState.onInput, bcInputFits] at h1 h2
  by_cases hk : k.sid < s.2.cap
  · simp only [hk, true_and, ↓reduceIte] at h1 h2
    refine ⟨outcome_of_poll_eq_some h1.symm, ?_⟩
    rw [(Prod.mk.inj h2).2, MultiBCState.getSession, lookup_upsertAssoc]
    dsimp only [BroadcastState.onInput]
    split_ifs <;> rfl
  · simp [hk] at h1

/-- Computable corrupt-sender equivocation test (works even when `msgCap κ = 0`). -/
@[expose] def multiDSEquivTest (n t : ℕ) (C : Finset (Fin n)) (sender : Fin n)
    (cosigners : List (Fin n)) (h₁ h₂ : Fin n) (aux : List Bool) :
    UCTest n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) :=
  let k : MultiBCSid n := ⟨0, sender⟩
  let stepAll := (honestSignersList C).foldr
    (fun i rest => queryAdv (.inr (.inl (k, .stepParty i))) >>= fun _ => rest) (pure ())
  let adv : ProbOracleComp _ _ := queryAdv (.inr (.inr (.inr (k, .advanceRound))))
  ⟨C, fun _ _ => do
    let _ ← (List.replicate t ()).foldr
      (fun _ rest => (stepAll >>= fun _ => adv) >>= fun _ => rest) (pure ())
    let _ ← stepAll
    let _ ← queryAdv (.inr (.inr (.inr (k, .inject h₁ ⟨[], sender :: cosigners⟩))))
    let _ ← adv
    let _ ← queryAdv (.inr (.inl (k, .stepParty h₁)))
    let _ ← queryAdv (.inr (.inl (k, .stepParty h₂)))
    let o₁ ← queryParty h₁ (k, .poll)
    let o₂ ← queryParty h₂ (k, .poll)
    return decide (o₁ = some (.delivered (some [])) ∧ o₂ = some (.delivered none)), aux⟩

/-- `multiDSEquivTest` uses `(t + 1) * (n - C.card + 1) + 5` total calls (`0` private coins). -/
theorem multiDSEquivTest_ucWithinCalls (n t : ℕ) (C : Finset (Fin n)) (sender : Fin n)
    (cosigners : List (Fin n)) (h₁ h₂ : Fin n) (aux : List Bool) (κ : ℕ) :
    ucWithinCalls κ ((t + 1) * (n - C.card + 1) + 5)
      (multiDSEquivTest n t C sender cosigners h₁ h₂ aux) := by
  dsimp only [ucWithinCalls, multiDSEquivTest]
  let qa (q : DSAdvQ n) := queryAdv (n := n) (In := DSIn n) (Out := DSOut) (AdvQ := DSAdvQ n)
    (AdvR := DSAdvR n) q
  have hs := foldr_seq_qb (fun i => qa (.inr (.inl (⟨0, sender⟩, .stepParty i)))) 1
    (fun _ => IsCostBounded.query (cost := fun _ => 1) _) (honestSignersList C)
  have hr := foldr_seq_qb (fun _ : Unit => (honestSignersList C).foldr (fun i r =>
      qa (.inr (.inl (⟨0, sender⟩, .stepParty i))) >>= fun _ => r) (pure ()) >>= fun _ =>
      qa (.inr (.inr (.inr (⟨0, sender⟩, .advanceRound)))))
    ((honestSignersList C).length * 1 + 1)
    (fun _ => hs.bind fun _ => IsCostBounded.query (cost := fun _ => 1) _) (List.replicate t ())
  refine (hr.bind fun _ => hs.bind fun _ => qb_pquery fun _ => qb_pquery fun _ => qb_pquery fun _ =>
    qb_pquery fun _ => qb_pquery fun _ => qb_pquery fun _ => .pure _ 0).mono ?_
  rw [List.length_replicate, length_honestSignersList]
  nlinarith

private structure EquivInv {n : ℕ} (C todo : Finset (Fin n)) (r : ℕ) (st : DSWordState n) :
    Prop where
  corrupt : st.2.corrupt = C
  round : st.2.currentRound = r
  prevHon : st.2.prevHonest = ∅
  empty : ∀ j, st.2.outbox j = ∅ ∧ st.2.injected j = ∅ ∧ st.2.prevInjected j = ∅ ∧
    st.1.extracted j = ∅
  sched : ∀ j ∉ C, if j ∈ todo then st.1.nextRound j = r ∧ st.2.ready j = false
    else st.1.nextRound j = r + 1 ∧ st.2.ready j = true
private theorem multiDS_adv_support {n t κ : ℕ} {cap msgCap : ℕ → ℕ} {C : Finset (Fin n)}
    {nq : MultiDSFullNetQ n} {s y}
    (hy : mSupp (corruptRouter C (multiDSWordProtocol n t cap msgCap κ C))
      (queryAdv (.inr nq)) s y) : y.2 = (multiDSWordStep t (cap κ) (msgCap κ) C (.inr nq) s).2 :=
  (Prod.mk.inj (mSupp_eq (a := (.inr (multiDSWordStep t (cap κ) (msgCap κ) C (.inr nq) s).1,
    (multiDSWordStep t (cap κ) (msgCap κ) C (.inr nq) s).2)) (by
      uc_norm! [mEval, queryAdv, corruptRouter_handle_inr_inr, multiDSWordProtocol, StateT.run])
    hy)).2
private theorem honestOutbox_empty {n : ℕ} (C : Finset (Fin n))
    {out : Fin n → Finset (SyncSigChain n (List Bool))} (h : ∀ j, out j = ∅) :
    honestOutboxChains C out = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hm =>
  (mem_honestOutboxChains_iff.mp hm).elim fun p hp => Finset.notMem_empty _ (h p ▸ hp.2)
private theorem multiDSGetSession_upsert {n : ℕ} (C : Finset (Fin n)) (k : MultiBCSid n)
    (v : DSWordState n) (tbl : MultiDSWordState n) :
    multiDSGetSession C (upsertAssoc k v tbl) k = v := by
  simp [multiDSGetSession, lookup_upsertAssoc]
section Equiv
variable {n t c mc : ℕ} {C : Finset (Fin n)} {k : MultiBCSid n}
private abbrev dsStep (t c mc : ℕ) {n : ℕ} (C : Finset (Fin n)) := multiDSWordStep t c mc C
private abbrev dsGet {n : ℕ} (C : Finset (Fin n)) (tbl : MultiDSWordState n) (k : MultiBCSid n) :=
  multiDSGetSession C tbl k
private theorem equivInv_step {r a rem tbl} (hk : k.sid < c) (hsC : k.sender ∈ C)
    (hrt : r < t + 1) (haC : a ∉ C) (hnd : a ∉ rem) (h : EquivInv C (a :: rem).toFinset r
      (dsGet C tbl k)) : EquivInv C rem.toFinset r
      (dsGet C (dsStep t c mc C (.inr (.inl (k, .stepParty a))) tbl).2 k) := by
  have hin := by
    simpa only [List.mem_toFinset, List.mem_cons, true_or, ↓reduceIte] using h.sched a haC
  let st := (dsGet C tbl k).1
  have hrc : dsRoundCompute k.sender t a r ∅ st =
      ({ st with nextRound := Function.update st.nextRound a (r + 1) }, some ∅) := by cases r with
    | zero => simp [dsRoundCompute, st, hin.1, show a ≠ k.sender from fun e => haC (e ▸ hsC)]
    | succ r' => ext : 1 <;> simp [dsRoundCompute, st, hin.1, show ¬ t + 1 < r' + 1 by omega, hrt,
        extractNew, relayNew]
  simp only [dsGet, dsStep, multiDSWordStep, multiDSNetQFits, hk, haC, not_false_eq_true, and_self,
    decide_true, ↓reduceIte, multiDSFullNetQEquiv, Equiv.coe_fn_mk, dsWordStep,
    multiDSGetSession_upsert, stepHonestPartyWord, SyncSigWordState.prevInbox, h.round, h.prevHon,
    (h.empty a).2.2.1, Finset.union_empty, ite_self, show (multiDSGetSession C tbl k).1 = st from
      rfl, hrc, SyncSigWordState.onInput, h.corrupt, hrt, hin.2]
  exact ⟨rfl, rfl, rfl, fun j => ⟨if hja : j = a then hja.symm ▸ (Function.update_self a _ _).trans
      (Finset.filter_empty _) else by simp [hja, (h.empty j).1], (h.empty j).2.1,
    (h.empty j).2.2.1, (h.empty j).2.2.2⟩, fun j hjC => if hja : j = a then by simp [hja, hnd]
    else by simpa only [List.mem_toFinset, List.mem_cons, hja, false_or,
      Function.update_of_ne hja] using h.sched j hjC⟩
private theorem equivInv_advance {r tbl} (hk : k.sid < c) (hrt : r < t + 1)
    (h : EquivInv C ∅ r (multiDSGetSession C tbl k)) :
    EquivInv C (honestSignersList C).toFinset (r + 1) (multiDSGetSession C
      (dsStep t c mc C (.inr (.inr (.inr (k, .advanceRound)))) tbl).2 k) := by
  have hs' j hj := by simpa only [Finset.notMem_empty, ↓reduceIte] using h.sched j hj
  simp only [dsStep, multiDSWordStep, multiDSNetQFits, hk, syncSigBackQFits, and_self, decide_true,
    ↓reduceIte, multiDSFullNetQEquiv, Equiv.coe_fn_mk, dsWordStep, dsSyncSigStepRouted,
    routedPure_inr, multiDSGetSession_upsert, SyncSigWordState.onBackdoor, h.corrupt, h.round, hrt,
    true_and, ite_eq_left (fun j hj => (hs' j hj).2), honestOutbox_empty C (fun p => (h.empty p).1)]
  exact ⟨rfl, rfl, rfl, fun j => ⟨rfl, rfl, (h.empty j).2.1, (h.empty j).2.2.2⟩,
    fun j hj => by simp [mem_honestSignersList.mpr hj, (hs' j hj).1]⟩
private theorem equiv_finish {cs : List (Fin n)} {h₁ h₂ tbl₂} (hk : k.sid < c)
    (hlen : cs.length = t) (hnodup : (k.sender :: cs).Nodup) (hsub : ∀ p ∈ k.sender :: cs, p ∈ C)
    (hh₁ : h₁ ∉ C) (hh₂ : h₂ ∉ C) (hne : h₁ ≠ h₂) (hi₂ : EquivInv C ∅ t (dsGet C tbl₂ k)) :
    let st := dsStep t c mc C
    let s₄ := (st (.inr (.inr (.inr (k, .advanceRound))))
      (st (.inr (.inr (.inr (k, .inject h₁ ⟨[], k.sender :: cs⟩)))) tbl₂).2).2
    let s₆ := (st (.inr (.inl (k, .stepParty h₂))) (st (.inr (.inl (k, .stepParty h₁))) s₄).2).2
    (st (.inl (h₁, (k, .poll))) s₆).1 = some (.delivered (some [])) ∧ (st (.inl (h₂, (k, .poll)))
      (st (.inl (h₁, (k, .poll))) s₆).2).1 = some (.delivered none) := by
  have hs' j hj := by simpa only [Finset.notMem_empty, ↓reduceIte] using hi₂.sched j hj
  have hval : (⟨[], k.sender :: cs⟩ : SyncSigChain n (List Bool)).isValid k.sender C
      (dsGet C tbl₂ k).2.signed t = true := by
    simpa [SyncSigChain.isValid, hnodup, hlen] using And.intro (Or.inl (hsub _ (by simp)))
      fun p hp => Or.inl (hsub p (List.mem_cons_of_mem _ hp))
  have hd : decideSingleton {([] : List Bool)} = some [] ∧
      decideSingleton (∅ : Finset (List Bool)) = none := ⟨rfl, rfl⟩
  simp [dsStep, multiDSWordStep, multiDSNetQFits, hk, hh₁, hh₂, syncSigBackQFits, bcInputFits,
    multiDSFullNetQEquiv, dsWordStep, dsSyncSigStepRouted, routedPure_inr, multiDSGetSession_upsert,
    SyncSigWordState.onBackdoor, hi₂.corrupt, Finset.nonempty_of_ne_empty
      (Finset.ne_empty_of_mem (hsub k.sender (List.mem_cons_self ..))), hi₂.round, hval,
    ite_eq_left (fun j hj => (hs' j hj).2), honestOutbox_empty C (fun p => (hi₂.empty p).1),
    stepHonestPartyWord, SyncSigWordState.prevInbox, (hi₂.empty h₁).2.1, (hi₂.empty h₂).2.1,
    (hi₂.empty h₁).2.2.2, (hi₂.empty h₂).2.2.2, hne.symm, hne, dsRoundCompute, (hs' h₁ hh₁).1,
    (hs' h₂ hh₂).1, extractNew, Finset.image_empty, Option.map_some, DSHybridState.decided, hd]
end Equiv

/-- Under threshold violation (`0 < cap κ`, `t + 1` distinct signers in `C`, distinct `h₁, h₂ ∉ C`),
`multiDSEquivTest` outputs `true` with probability `1` (including `msgCap κ = 0`). -/
theorem ucDummyGame_multiDSWord_equivTest_eq_pure_true {n t κ : ℕ} (cap msgCap : ℕ → ℕ)
    {C : Finset (Fin n)} {sender : Fin n} {cosigners : List (Fin n)} {h₁ h₂ : Fin n}
    (aux : List Bool) (hcap : 0 < cap κ) (hlen : cosigners.length = t)
    (hnodup : (sender :: cosigners).Nodup) (hsub : ∀ p ∈ sender :: cosigners, p ∈ C)
    (hh₁ : h₁ ∉ C) (hh₂ : h₂ ∉ C) (hne : h₁ ≠ h₂) :
    ucDummyGame (multiDSWordProtocol n t cap msgCap)
      (multiDSEquivTest n t C sender cosigners h₁ h₂ aux) κ = PMF.pure true := by
  refine (PMF.map_id _).symm.trans (PMF.map_eq_pure_iff.mpr fun b hb => show b = _ from ?_)
  let M := corruptRouter C (multiDSWordProtocol n t cap msgCap κ C)
  let k : MultiBCSid n := ⟨0, sender⟩
  obtain ⟨s₀, hi, _, hy⟩ := mem_support_eval_run M
    (by simpa only [ucDummyGame, ucGame, exec_dummyAdversary, multiDSEquivTest] using hb)
  obtain rfl : s₀ = ([] : MultiDSWordState n) := (PMF.mem_support_pure_iff _ _).mp hi
  have hlist r hrt s (hs : EquivInv C (honestSignersList C).toFinset r (multiDSGetSession C s k)) :=
    mem_support_foldr_seq M (fun i => queryAdv (.inr (.inl (k, .stepParty i))))
      (fun rem s => EquivInv C rem.toFinset r (multiDSGetSession C s k) ∧ rem.Nodup ∧
        ∀ j ∈ rem, j ∉ C) (fun a _ _ ⟨hi', hnd, hc⟩ _ hy' =>
        ⟨multiDS_adv_support hy' ▸ equivInv_step hcap (hsub sender (List.mem_cons_self ..)) hrt
          (hc a (List.mem_cons_self ..)) (List.nodup_cons.mp hnd).1 hi',
         (List.nodup_cons.mp hnd).2, fun j hj => hc j (List.mem_cons_of_mem a hj)⟩)
      (honestSignersList C) s ⟨hs, nodup_honestSignersList C, fun _ => mem_honestSignersList.mp⟩
  obtain ⟨⟨_, s₁⟩, hx₁, hy⟩ := support_bind M hy
  obtain ⟨⟨_, s₂⟩, hx₂, hy⟩ := support_bind M hy
  obtain ⟨⟨_, s₃⟩, hx₃, hy⟩ := support_bind M hy
  obtain ⟨⟨_, s₄⟩, hx₄, hy⟩ := support_bind M hy
  obtain ⟨⟨_, s₅⟩, hx₅, hy⟩ := support_bind M hy
  obtain ⟨⟨_, s₆⟩, hx₆, hy⟩ := support_bind M hy
  obtain ⟨⟨o₁, s₇⟩, hx₇, hy⟩ := support_bind M hy
  obtain ⟨⟨o₂, _⟩, hx₈, hy⟩ := support_bind M hy
  obtain ⟨rfl, -⟩ := Prod.mk.inj (mSupp_pure M hy)
  have hi₀ : EquivInv C (honestSignersList C).toFinset 0 (dsGet C [] k) := ⟨rfl, rfl, rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ hj => by simp [multiDSGetSession, multiDSInitSession, mem_honestSignersList.mpr hj]⟩
  have hi₁ := (mem_support_foldr_seq M (fun _ : Unit => (honestSignersList C).foldr
      (fun i rest => queryAdv (.inr (.inl (k, .stepParty i))) >>= fun _ => rest) (pure ()) >>=
      fun _ => queryAdv (.inr (.inr (.inr (k, .advanceRound))))) (fun rem s => rem.length ≤ t ∧
      EquivInv C (honestSignersList C).toFinset (t - rem.length) (multiDSGetSession C s k))
    (fun _ rem s ⟨hl, hs⟩ _ hy' => let ⟨u, hu, ha⟩ := support_bind M hy'
      ⟨Nat.le_of_succ_le hl, (Nat.sub_add_cancel (Nat.le_sub_of_add_le'
        (by simpa only [List.length_cons] using hl))).symm ▸ multiDS_adv_support ha ▸
        equivInv_advance hcap (by omega) (by simpa only [List.toFinset_nil, List.length_cons,
          Nat.sub_sub] using (hlist _ (by omega) s hs u hu).1)⟩) (List.replicate t ()) []
    (by simpa only [List.length_replicate, Nat.sub_self] using And.intro le_rfl hi₀) _ hx₁).2
  have hpoll (h : Fin n) (hh : h ∉ C) {s y} (hp : mSupp M (queryParty h (k, .poll)) s y) :
      y = multiDSWordStep t (cap κ) (msgCap κ) C (.inl (h, (k, .poll))) s :=
    mSupp_eq (by uc_norm! [M, mEval, queryParty, corruptRouter_handle_inl_of_notMem C _ hh,
      multiDSWordProtocol, StateT.run]) hp
  rw [decide_eq_true_eq, congrArg Prod.fst (hpoll h₂ hh₂ hx₈), congrArg Prod.fst (hpoll h₁ hh₁ hx₇),
    congrArg Prod.snd (hpoll h₁ hh₁ hx₇), multiDS_adv_support hx₆, multiDS_adv_support hx₅,
    multiDS_adv_support hx₄, multiDS_adv_support hx₃]
  exact equiv_finish hcap hlen hnodup hsub hh₁ hh₂ hne
    (by simpa only [List.toFinset_nil] using (hlist t (Nat.lt_succ_self t) s₁ hi₁ _ hx₂).1)

/-- Every simulator `Sim` fails `multiDSEquivTest` with probability `1` on `fMultiBCWord`. -/
theorem ucGame_fMultiBCWord_equivTest_eq_pure_false {n t κ : ℕ} (cap msgCap : ℕ → ℕ)
    (Sim : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (C : Finset (Fin n)) (sender : Fin n) (cosigners : List (Fin n)) (h₁ h₂ : Fin n)
    (aux : List Bool) :
    ucGame (fMultiBCWord n cap msgCap).toProtocol Sim
      (multiDSEquivTest n t C sender cosigners h₁ h₂ aux) κ = PMF.pure false := by
  refine (PMF.map_id _).symm.trans (PMF.map_eq_pure_iff.mpr fun b hb => show b = _ from ?_)
  let M := execMachine (fMultiBCWord n cap msgCap).toProtocol Sim κ C
  obtain ⟨_, -, _, hy⟩ := mem_support_eval_run M hb
  iterate 6 obtain ⟨_, -, hy⟩ := support_bind M hy
  obtain ⟨⟨_, s₁⟩, h₁s, hy⟩ := support_bind M hy
  obtain ⟨⟨_, _⟩, h₂s, hy⟩ := support_bind M hy
  obtain ⟨rfl, -⟩ := Prod.mk.inj (mSupp_pure M hy)
  rw [decide_eq_false_iff_not]
  rintro ⟨rfl, rfl⟩
  obtain ⟨⟨_, hv₁, he₁⟩, hs₁⟩ := multiBC_poll_some cap msgCap Sim κ ⟨0, sender⟩ h₁s
  obtain ⟨⟨_, hv₂, he₂⟩, -⟩ := multiBC_poll_some cap msgCap Sim κ ⟨0, sender⟩ h₂s
  exact absurd (he₁.trans ((Option.some_injective _ (hv₁.symm.trans (hs₁ ▸ hv₂))) ▸ he₂.symm))
    (by decide)

/-- Per-`C` sharpness (`test.corrupted = C ∧ ucWithinCalls`) at `t < C.card`, `C.card + 2 ≤ n`,
`0 < cap κ`, `ε κ qZ < 1` (even `msgCap κ = 0`). -/
theorem not_multiDSWord_indistinguishableWithin_ucWithinCalls_of_lt_card {n t κ qZ : ℕ}
    (cap msgCap : ℕ → ℕ) (Sim : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    {ε : ℕ → ℕ → ℝ≥0} (C : Finset (Fin n)) (ht : t < C.card) (hhon : C.card + 2 ≤ n)
    (hcap : 0 < cap κ) (hq : (t + 1) * (n - C.card + 1) + 5 ≤ qZ) (hε : ε κ qZ < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (multiDSWordProtocol n t cap msgCap))
      (ucGame (fMultiBCWord n cap msgCap).toProtocol Sim)
      (fun κ q test => test.corrupted = C ∧ ucWithinCalls κ q test) ε := by
  classical
  have htake : (C.toList.take (t + 1)).length = t + 1 :=
    List.length_take.trans (Nat.min_eq_left (Finset.length_toList C ▸ ht))
  cases hch : C.toList.take (t + 1) with
  | nil => simp [hch] at htake
  | cons sender cosigners =>
    obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := (Finset.one_lt_card (s := Cᶜ)).mp
      (by simpa only [Finset.card_compl, Fintype.card_fin] using (by omega : 1 < n - C.card))
    exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le (c := 0)
      (ucDummyGame_multiDSWord_equivTest_eq_pure_true cap msgCap [] hcap
        (by simpa [hch] using htake) (hch ▸ C.nodup_toList.take)
        (fun p hp => Finset.mem_toList.mp (List.mem_of_mem_take (hch ▸ hp)))
        (Finset.mem_compl.mp hh₁) (Finset.mem_compl.mp hh₂) hne)
      (by simp [ucGame_fMultiBCWord_equivTest_eq_pure_false cap msgCap Sim C sender cosigners
        h₁ h₂ []])
      ⟨rfl, (multiDSEquivTest_ucWithinCalls n t C sender cosigners h₁ h₂ [] κ).mono hq⟩
      (by simpa only [tsub_zero] using hε)

/-- Computable `10`-call forgery-injection test at `n = 2, t = 1, C = {0}`, `sender = 1`. -/
@[expose] def multiDSSigForgeTest (forge : List Bool → List Bool) (aux : List Bool) :
    UCTest 2 (MultiBCInput 2) (BroadcastOutput (List Bool))
      (RoutedNetQ 2 (MultiBCInput 2) (MultiDSSigFullNetQ 2))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR 2)) :=
  let k : MultiBCSid 2 := ⟨0, 1⟩
  let adv : ProbOracleComp _ _ := queryAdv (.inr (.inr (.inr (.inr (.inr (k, .advanceRound))))))
  ⟨{0}, fun _ _ => do
    let _ ← queryAdv (.inr (.inr (.inr (.inl (k, .publishKey 1)))))
    let rpk ← queryAdv (.inr (.inr (.inr (.inr (.inr (k, .inspectKey 1))))))
    match rpk with
    | .inr (.inr (.inr (.inr (.inr (.key (some pk)))))) =>
      let _ ← queryAdv (.inr (.inr (.inr (.inr (.inr (k, .inject 1 ⟨[], [⟨1, forge pk⟩]⟩))))))
      let _ ← queryParty 1 (k, .broadcast [false])
      let _ ← queryAdv (.inr (.inl (k, .stepParty 1)))
      let _ ← adv
      let _ ← queryAdv (.inr (.inl (k, .stepParty 1)))
      let _ ← adv
      let _ ← queryAdv (.inr (.inl (k, .stepParty 1)))
      let out ← queryParty 1 (k, .poll)
      return decide (out = some (.delivered none))
    | _ => return false, aux⟩

/-- `multiDSSigForgeTest` uses at most `10` total calls (`0` private coins). -/
theorem multiDSSigForgeTest_ucWithinCalls (forge : List Bool → List Bool) (aux : List Bool)
    (κ : ℕ) : ucWithinCalls κ 10 (multiDSSigForgeTest forge aux) := by
  dsimp only [ucWithinCalls, multiDSSigForgeTest]
  refine (qb_pquery fun _ => qb_pquery (b := 8) fun rpk => ?_).mono (by decide)
  rcases rpk with _ | (_ | (_ | (_ | (_ | ((_ | _) | _ | _ | _))))) <;>
    dsimp only <;> try exact .pure false 8
  exact (qb_pquery fun _ => qb_pquery fun _ => qb_pquery fun _ => qb_pquery fun _ =>
    qb_pquery fun _ => qb_pquery fun _ => qb_pquery fun _ => qb_pquery fun _ =>
    .pure _ 0).mono (by decide)

private abbrev EUF2Tbl := List (MultiBCSid 2 × DSHybridState 2 (List Bool))
private abbrev EUF2Net := MultiSyncNetState 2 (SyncSignedChain 2)
private abbrev EUF2Spec := execSpec 2 (DSIn 2) DSOut (DSSigAdvQ 2) (DSSigAdvR 2)
private abbrev EUF2St (S : WordSignatureScheme) (κ : ℕ) :=
  EUF2Tbl × SyncSigBoundedKeys S 2 κ × EUF2Net
private abbrev k01 : MultiBCSid 2 := ⟨0, 1⟩
private abbrev C02 : Finset (Fin 2) := {0}
private abbrev EUF2M (S : WordSignatureScheme) (cap msgCap : ℕ → ℕ) (κ : ℕ) :=
  corruptRouter C02 (multiDSWordProtocolOfEUFCMA S 2 1 cap msgCap κ C02)
private abbrev eufP (S : WordSignatureScheme) (cap msgCap : ℕ → ℕ) (κ : ℕ) :=
  corruptRouter C02 (multiSyncSigProtocol S 2 2 cap msgCap κ C02)
private noncomputable abbrev eufEval {α : Type} (S : WordSignatureScheme) (cap msgCap : ℕ → ℕ)
    (κ : ℕ) := mEval (α := α) (EUF2M S cap msgCap κ)
private abbrev eufSupp {α : Type} (S : WordSignatureScheme) (cap msgCap : ℕ → ℕ) (κ : ℕ) :=
  mSupp (α := α) (EUF2M S cap msgCap κ)
private abbrev eufInbox (S : WordSignatureScheme) (mc r : ℕ)
    (ns : SyncNetState 2 (SyncSignedChain 2)) := ((verifiedInbox (taggedWordSig S k01) 1 ns.pks r
    (if r = 0 then ∅ else ns.prevInbox 1)).image SyncSignedChain.toChain).filter (·.msg.length ≤ mc)

section EUF2
variable {κ : ℕ} {S : WordSignatureScheme} {cap msgCap : ℕ → ℕ}

private theorem euf_subNet {α : Type} {sq : MultiSyncSigFullNetQ 2} {tblH bk} {netSt : EUF2Net}
    {fn : DSSigAdvR 2 → ProbOracleComp EUF2Spec α} {y out s0 s'}
    (hy : eufSupp S cap msgCap κ (queryAdv (.inr (.inr (.inr sq))) >>= fn) (tblH, bk, netSt) y)
    (hk : (multiSyncSigFullNetQEquiv 2 sq).1 = k01) (hnc : netSt.cap = cap κ)
    (hs0 : netSt.getSession k01 = s0) (hfit : multiSyncSigNetQFits C02 (cap κ) sq = true)
    (hpure : syncSigProtocolStep (taggedWordSig S k01) 1 2 C02
      (.inr (multiSyncSigFullNetQEquiv 2 sq).2) (bk.keys, s0) = pure (out, bk.keys, s')) :
    ∃ n' : EUF2Net, n'.cap = cap κ ∧ n'.getSession k01 = s' ∧
      eufSupp S cap msgCap κ (fn (.inr (.inr (.inr out)))) (tblH, bk, n') y := by
  obtain ⟨x, hx, hrest⟩ := support_bind (EUF2M S cap msgCap κ) hy
  let n' : EUF2Net := ⟨netSt.cap, netSt.corrupt, upsertAssoc k01 s' netSt.sessions⟩
  have hp : eufEval S cap msgCap κ (queryAdv (.inr (.inr (.inr sq)))) (tblH, bk, netSt) =
      PMF.pure (.inr (.inr (.inr out)), tblH, bk, n') :=
    ((congrArg Machine.closeEval (Machine.runFrom_query (EUF2M S cap msgCap κ)
      (.inr (.inr (.inr (.inr sq)))) (tblH, bk, netSt))).trans
      (closeEval_corruptRouter_compose_subNet (multiDSHybrid 2 1 cap msgCap)
        (multiSyncSigProtocol S 2 2 cap msgCap) κ C02 (.inr sq) tblH (bk, netSt))).trans (by
      uc_norm! [closeEval_corruptRouter_inr_inr, multiSyncSigProtocol_handle_eq,
        multiSyncSigProtocolStep, hnc, hfit, hk, hs0, hpure, ↓reduceIte, ProbComp.eval_pure,
        PMF.map, PMF.pure_bind, Function.comp_def, n', k01])
  obtain rfl : x = (.inr (.inr (.inr out)), tblH, bk, n') := mSupp_eq hp hx
  exact ⟨n', hnc, by simp [n', MultiSyncNetState.getSession, lookup_upsertAssoc], hrest⟩
private theorem euf_party {α : Type} {x : DSIn 2} {tblH tblH' bk} {netSt : EUF2Net}
    {fn : Option DSOut → ProbOracleComp EUF2Spec α} {y r}
    (hy : eufSupp S cap msgCap κ (queryParty 1 x >>= fn) (tblH, bk, netSt) y)
    (h : ((multiDSHybrid 2 1 cap msgCap κ C02).handle (.inl (1, x))).run tblH = pure (r, tblH')) :
    eufSupp S cap msgCap κ (fn r) (tblH', bk, netSt) y := by
  obtain ⟨z, hz, hrest⟩ := support_bind (EUF2M S cap msgCap κ) hy
  have h1 : (1 : Fin 2) ∉ C02 := by decide
  have heq : eufEval S cap msgCap κ (queryParty 1 x) (tblH, bk, netSt) =
      PMF.pure (r, tblH', bk, netSt) :=
    (congrArg Machine.closeEval (Machine.runFrom_query (EUF2M S cap msgCap κ) (.inl (1, x))
      (tblH, bk, netSt))).trans ((closeEval_corruptRouter_compose_party_pure
        (multiDSHybrid 2 1 cap msgCap) (multiSyncSigProtocol S 2 2 cap msgCap) κ C02 1 x tblH tblH'
        (bk, netSt) r fun _ => h).trans (ite_eq_right (fun hm => h1 hm) ▸ rfl))
  obtain rfl : z = (r, tblH', bk, netSt) := mSupp_eq heq hz
  exact hrest
private theorem euf_oracle (x : SyncSigIn 2 (List Bool)) (bk : SyncSigBoundedKeys S 2 κ)
    (st : EUF2Net) :
    Machine.closeEval (((eufP S cap msgCap κ).handle (.inl (1, k01, x))).run (bk, st)) =
      (multiSyncSigProtocolStep S 2 (msgCap κ) C02 (.inl (1, k01, x)) (bk, st)).eval :=
  (congrArg Machine.closeEval ((congrArg (StateT.run · (bk, st))
    (corruptRouter_handle_inl_of_notMem C02 (multiSyncSigProtocol S 2 2 cap msgCap κ C02)
      (by decide) (k01, x))).trans
    (multiSyncSigProtocol_handle_eq S 2 cap msgCap C02 (.inl (1, k01, x)) (bk, st)))).trans
    (Machine.closeEval_sample _)
private theorem euf_step1_head {r : ℕ} {tblH : EUF2Tbl} {bk : SyncSigBoundedKeys S 2 κ}
    {netSt : EUF2Net} {stH' cs?} (hcap : 0 < cap κ) (hnc : netSt.cap = cap κ)
    (hcur : (netSt.getSession k01).currentRound = r)
    (hrc : dsRoundCompute (1 : Fin 2) 1 1 r (eufInbox S (msgCap κ) r (netSt.getSession k01))
      ((tblH.lookup k01).getD {}) = (stH', cs?)) :
    eufEval S cap msgCap κ (queryAdv (.inr (.inl (k01, .stepParty 1)))) (tblH, bk, netSt) =
      (ProbOracleComp.runWith (fun q t => Machine.closeEval (((eufP S cap msgCap κ).handle
        (.inl q)).run t)) (match cs? with
          | some cs => ProbOracleComp.query (1, k01, .sendRound r cs) >>= fun _ =>
              pure (.ack, upsertAssoc k01 stH' tblH)
          | none => pure (.ack, upsertAssoc k01 stH' tblH))
        ((bk, ⟨netSt.cap, netSt.corrupt, upsertAssoc k01 (netSt.getSession k01)
          netSt.sessions⟩) : (eufP S cap msgCap κ).State)).map
        fun ((reply, sA'), sP') => (.inr (.inl reply), (sA', sP')) := by
  have h1 : (1 : Fin 2) ∉ C02 := by decide
  let sP : (eufP S cap msgCap κ).State := (bk, netSt)
  let sP₁ : (eufP S cap msgCap κ).State :=
    (bk, { netSt with sessions := upsertAssoc k01 (netSt.getSession k01) netSt.sessions })
  have hrb : Machine.closeEval (((eufP S cap msgCap κ).handle (.inl (1, k01, .readInbox))) sP) =
      PMF.pure (some (.inbox r (eufInbox S (msgCap κ) r (netSt.getSession k01))), sP₁) :=
    (euf_oracle (cap := cap) (msgCap := msgCap) .readInbox bk netSt).trans (by
      simp only [multiSyncSigProtocolStep, hnc, hcap, syncSigInFits, h1, not_false_eq_true,
        and_self, ↓reduceIte, syncSigProtocolStep, hcur, map_pure, Option.map_some,
        filterSyncSigOut, ProbComp.eval_pure, sP₁, eufInbox, k01]
      rfl)
  refine ((congrArg Machine.closeEval (Machine.runFrom_query (EUF2M S cap msgCap κ)
    (.inr (.inr (.inl (k01, .stepParty 1)))) (tblH, bk, netSt))).trans
    (closeEval_corruptHybrid_inr_inr_inl (M := multiDSHybrid 2 1 cap msgCap κ C02)
      (P := eufP S cap msgCap κ) C02 (k01, .stepParty 1) (sA := tblH) (sP := sP))).trans
    (congrArg (PMF.map _) ?_)
  simp only [multiDSHybrid, StateT.run, hcap, h1, not_false_eq_true, and_self, ↓reduceIte]
  rw [ProbOracleComp.runWith_bind _ _ _ sP, ProbOracleComp.runWith_query _ _ sP, hrb, PMF.pure_bind]
  simp only [hrc, k01]
  cases cs? <;> rfl
private theorem euf_step1_none {r : ℕ} {α : Type} {tblH : EUF2Tbl} {bk netSt stH'}
    {fn : DSSigAdvR 2 → ProbOracleComp EUF2Spec α} {y} (hcap : 0 < cap κ) (hnc : netSt.cap = cap κ)
    (hcur : (netSt.getSession k01).currentRound = r)
    (hrc : dsRoundCompute (1 : Fin 2) 1 1 r (eufInbox S (msgCap κ) r (netSt.getSession k01))
      ((tblH.lookup k01).getD {}) = (stH', none)) (hy : eufSupp S cap msgCap κ
      (queryAdv (.inr (.inl (k01, .stepParty 1))) >>= fn) (tblH, bk, netSt) y) : ∃ n' : EUF2Net,
      eufSupp S cap msgCap κ (fn (.inr (.inl .ack))) (upsertAssoc k01 stH' tblH, bk, n') y := by
  obtain ⟨x, hx, hrest⟩ := support_bind (EUF2M S cap msgCap κ) hy
  let net₁ : EUF2Net :=
    { netSt with sessions := upsertAssoc k01 (netSt.getSession k01) netSt.sessions }
  obtain rfl : x = (.inr (.inl .ack), upsertAssoc k01 stH' tblH, bk, net₁) := mSupp_eq
    ((euf_step1_head hcap hnc hcur hrc).trans ((congrArg (PMF.map _) (ProbOracleComp.runWith_pure _
      _ ((bk, net₁) : (eufP S cap msgCap κ).State))).trans (by
        simp only [PMF.map, PMF.pure_bind]
        rfl))) hx
  exact ⟨net₁, hrest⟩
private theorem euf_step_adv {r : ℕ} {α : Type} {tblH : EUF2Tbl} {bk : SyncSigBoundedKeys S 2 κ}
    {netSt : EUF2Net} {stH' cs} {fn : DSSigAdvR 2 → ProbOracleComp EUF2Spec α} {y}
    (hcap : 0 < cap κ) (hlt : r < 2) (hnc : netSt.cap = cap κ)
    (hcor : (netSt.getSession k01).corrupt = C02)
    (hcur : (netSt.getSession k01).currentRound = r) (hrdy : (netSt.getSession k01).ready 1 = false)
    (hpk : (netSt.getSession k01).pks 1 = some (bk.keys 1).pk)
    (hrc : dsRoundCompute (1 : Fin 2) 1 1 r (eufInbox S (msgCap κ) r (netSt.getSession k01))
      ((tblH.lookup k01).getD {}) = (stH', some cs)) (hcs : ∀ ch ∈ cs, ch.msg.length ≤ msgCap κ)
    (hy : eufSupp S cap msgCap κ (queryAdv (.inr (.inl (k01, .stepParty 1))) >>= fun _ =>
      queryAdv (.inr (.inr (.inr (.inr (.inr (k01, .advanceRound)))))) >>= fn)
      (tblH, bk, netSt) y) :
    ∃ n' : EUF2Net, n'.cap = cap κ ∧ (n'.getSession k01).corrupt = C02 ∧
      (n'.getSession k01).currentRound = r + 1 ∧ (n'.getSession k01).pks 1 = some (bk.keys 1).pk ∧
      (n'.getSession k01).ready 1 = false ∧
      (n'.getSession k01).prevInjected 1 = (netSt.getSession k01).injected 1 ∧
      eufSupp S cap msgCap κ (fn (.inr (.inr (.inr (.inr (.inr (.advanced true)))))))
        (upsertAssoc k01 stH' tblH, bk, n') y := by
  obtain ⟨x, hx, hrest⟩ := support_bind (EUF2M S cap msgCap κ) hy
  have h1 : (1 : Fin 2) ∉ C02 := by decide
  let ns := netSt.getSession k01
  let net₁ : EUF2Net := ⟨netSt.cap, netSt.corrupt, upsertAssoc k01 ns netSt.sessions⟩
  let sP₁ : (eufP S cap msgCap κ).State := (bk, net₁)
  let mkN (pkts : Finset (SyncSignedChain 2)) : EUF2Net := ⟨netSt.cap, netSt.corrupt,
    upsertAssoc k01 (ns.onInput 2 1 (.sendRound r pkts)).2 net₁.sessions⟩
  let net₂ (pkts : Finset (SyncSignedChain 2)) : (eufP S cap msgCap κ).State := (bk, mkN pkts)
  let batch := signRoundBatch (taggedWordSig S k01) 1 1 (bk.keys 1).sk r ns.pks
    (if r = 0 then ∅ else ns.prevInbox 1) cs
  let f : Finset (SyncSignedChain 2) → DSSigAdvR 2 × EUF2St S κ :=
    fun pkts => (.inr (.inl .ack), upsertAssoc k01 stH' tblH, bk, mkN pkts)
  have hsd : Machine.closeEval (((eufP S cap msgCap κ).handle (.inl (1, k01, .sendRound r cs))).run
      sP₁) = batch.eval.map fun pkts => (some .ack, net₂ pkts) :=
    (euf_oracle (cap := cap) (msgCap := msgCap) (.sendRound r cs) bk net₁).trans (by
      simp only [multiSyncSigProtocolStep, net₁, hnc, hcap, syncSigInFits, h1, decide_eq_true hcs,
        not_false_eq_true, and_self, ↓reduceIte, syncSigProtocolStep, MultiSyncNetState.getSession,
        lookup_upsertAssoc, Option.getD_some,
        show ns.registerKey 1 (bk.keys 1).pk = ns by simp [ns, SyncNetState.registerKey, hpk],
        show ns.currentRound = r from hcur, hlt, show ns.ready 1 = false from hrdy,
        ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
        Option.map_some, filterSyncSigOut, batch, net₂, mkN, k01]
      rfl)
  have hp : eufEval S cap msgCap κ (queryAdv (.inr (.inl (k01, .stepParty 1)))) (tblH, bk, netSt) =
      batch.eval.map f := (euf_step1_head hcap hnc hcur hrc).trans (by
    dsimp only
    rw [ProbOracleComp.runWith_bind _ _ _ sP₁, ProbOracleComp.runWith_query _ _ sP₁, hsd,
      PMF.bind_map]
    simp only [ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, net₂, f]
    rfl)
  let x' : DSSigAdvR 2 × EUF2St S κ := x
  obtain ⟨pkts, -, hxeq⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (show x' ∈ (batch.eval.map f).support from hp ▸ hx)
  obtain rfl : x = f pkts := hxeq.symm
  have hm : ((mkN pkts).getSession k01).corrupt = C02 ∧ ((mkN pkts).getSession k01).currentRound = r
      ∧ ((mkN pkts).getSession k01).pks 1 = some (bk.keys 1).pk ∧
      ((mkN pkts).getSession k01).injected 1 = ns.injected 1 ∧
      ((mkN pkts).getSession k01).ready 1 = true := by
    simp [mkN, MultiSyncNetState.getSession, lookup_upsertAssoc, SyncNetState.onInput, h1, hlt,
      show ns.corrupt = C02 from hcor, show ns.currentRound = r from hcur,
      show ns.ready 1 = false from hrdy, show ns.pks 1 = some (bk.keys 1).pk from hpk]
  have hall : ∀ j : Fin 2, j ∉ C02 → ((mkN pkts).getSession k01).ready j = true :=
    fun j hj => by fin_cases j <;> simp_all [C02]
  obtain ⟨n', hc, hgs, hrest'⟩ := euf_subNet (sq := .inr (.inr (k01, .advanceRound)))
    (out := .inr (.inr (.advanced true))) (s' := (((mkN pkts).getSession k01).onBackdoor 2
      .advanceRound).2) hrest rfl hnc rfl (by simp [multiSyncSigNetQFits, hcap]) (by
      simp only [multiSyncSigFullNetQEquiv, Equiv.coe_fn_mk, syncSigProtocolStep, routedPure_inr,
        SyncNetState.onBackdoor, hm.1, hm.2.1, hlt, true_and, ite_eq_left hall])
  have ha : (n'.getSession k01).corrupt = C02 ∧ (n'.getSession k01).currentRound = r + 1 ∧
      (n'.getSession k01).pks 1 = some (bk.keys 1).pk ∧ (n'.getSession k01).ready 1 = false ∧
      (n'.getSession k01).prevInjected 1 = ns.injected 1 :=
    by simp [hgs, SyncNetState.onBackdoor, hm, C02, hlt]
  exact ⟨n', hc, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, hrest'⟩
private theorem euf_init_ver {forge : List Bool → List Bool} {s₀ : (EUF2M S cap msgCap κ).State}
    (hinit : s₀ ∈ (EUF2M S cap msgCap κ).init.eval.support)
    (hforge : ∀ pk sk, (pk, sk) ∈ (S.keyGen κ).eval.support →
      S.verify pk (tagSyncSigMsg k01 []) (forge pk) = true) :
    ∃ bk' : SyncSigBoundedKeys S 2 κ, s₀ = ([], bk', MultiSyncNetState.init (cap κ) C02) ∧
      S.verify (bk'.keys 1).pk (tagSyncSigMsg k01 []) (forge (bk'.keys 1).pk) = true := by
  let I := MultiSyncNetState.init (W := SyncSignedChain 2) (cap κ) C02
  let t₀ : EUF2St S κ := s₀
  obtain ⟨bk', hbk, hs₀Eq⟩ := (PMF.mem_support_bind_iff _ _ _).mp (show t₀ ∈
      ((sampleHonestKeysBounded S 2 κ C02).eval.bind fun bk => PMF.pure ([], bk, I)).support from
    (show (EUF2M S cap msgCap κ).init.eval = _ from by
      change ((multiSyncSigProtocol S 2 2 cap msgCap κ C02).init >>= fun sP =>
        pure ([] : EUF2Tbl) >>= fun sA => pure (sA, sP)).eval = _
      rw [multiSyncSigProtocol_init_eq]
      exact (ProbComp.eval_bind ((·, I) <$> sampleHonestKeysBounded S 2 κ C02) _).trans (by
        simp only [I, ProbComp.eval_map, PMF.bind_map, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.pure_bind, Function.comp_def]
        rfl)) ▸ hinit)
  have hm : bk'.keys ∈ (sampleHonestKeys S 2 κ C02).eval.support := by
    rw [← keys_map_sampleHonestKeysBounded S 2 κ C02, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨bk', hbk, rfl⟩
  obtain ⟨⟨pk, sk⟩, hkp, heq⟩ := by
    simpa only [show (1 : Fin 2) ∉ C02 by decide, ↓reduceIte, ProbComp.eval_map,
      PMF.mem_support_map_iff] using (ProbComp.mem_support_pi_iff _ bk'.keys).mp hm 1
  exact ⟨bk', (PMF.mem_support_pure_iff _ _).mp hs₀Eq, heq ▸ hforge pk sk hkp⟩

end EUF2

/-- When `0 < cap κ`, `1 ≤ msgCap κ`, and `forge` verifies `[]` on `S.keyGen κ`, outputs `true`. -/
theorem ucDummyGame_multiDSWordOfEUFCMA_forgeTest_eq_pure_true {κ : ℕ} (S : WordSignatureScheme)
    (cap msgCap : ℕ → ℕ) (forge : List Bool → List Bool) (aux : List Bool)
    (hcap : 0 < cap κ) (hmsg : 1 ≤ msgCap κ)
    (hforge : ∀ pk sk, (pk, sk) ∈ (S.keyGen κ).eval.support →
      S.verify pk (tagSyncSigMsg ⟨(0 : ℕ), (1 : Fin 2)⟩ []) (forge pk) = true) :
    ucDummyGame (multiDSWordProtocolOfEUFCMA S 2 1 cap msgCap)
      (multiDSSigForgeTest forge aux) κ = PMF.pure true := by
  refine (PMF.map_id _).symm.trans (PMF.map_eq_pure_iff.mpr fun b hb => show b = _ from ?_)
  obtain ⟨s₀, hinit, _, hy⟩ := mem_support_eval_run (EUF2M S cap msgCap κ)
    (by simpa only [ucDummyGame, ucGame, exec_dummyAdversary, multiDSSigForgeTest, C02] using hb)
  obtain ⟨bk', rfl, hver⟩ := euf_init_ver hinit hforge
  let qk := (bk'.keys 1).pk
  let s1 : SyncNetState 2 (SyncSignedChain 2) := SyncNetState.registerKey 1 qk { corrupt := C02 }
  let s3 := (s1.onBackdoor 2 (.inject 1 ⟨[], [⟨1, forge qk⟩]⟩)).2
  have hs3p : s3.corrupt = C02 ∧ s3.currentRound = 0 ∧ s3.pks 1 = some qk ∧ s3.ready 1 = false ∧
      ⟨[], [⟨1, forge qk⟩]⟩ ∈ s3.injected 1 := by simp [s3, s1, SyncNetState.onBackdoor,
        SyncNetState.registerKey, C02]
  obtain ⟨_, hc₁, hs₁, hy⟩ := euf_subNet (out := .inl .ack) (s' := s1) hy rfl rfl rfl
    (by simp [multiSyncSigNetQFits, hcap, C02]) (by simp [multiSyncSigFullNetQEquiv,
      syncSigProtocolStep, s1, qk, MultiSyncNetState.getSession, MultiSyncNetState.init])
  obtain ⟨_, hc₂, hs₂, hy⟩ := euf_subNet (out := .inr (.inr (.key (some qk)))) (s' := s1) hy rfl
    hc₁ hs₁ (by simp [multiSyncSigNetQFits, hcap]) (by simp [multiSyncSigFullNetQEquiv,
      syncSigProtocolStep, routedPure_inr, SyncNetState.onBackdoor, s1, SyncNetState.registerKey])
  obtain ⟨_, hc₃, hs₃, hy⟩ := euf_subNet (out := .inr (.inr (.injected true))) (s' := s3) hy rfl
    hc₂ hs₂ (by simp [multiSyncSigNetQFits, hcap]) (by simp [multiSyncSigFullNetQEquiv,
      syncSigProtocolStep, routedPure_inr, SyncNetState.onBackdoor, s3, s1,
      SyncNetState.registerKey, C02])
  have hy := euf_party (r := none) (tblH' := [(k01, { senderInput := some [false] })]) hy (by
    simp [multiDSHybrid, StateT.run, C02, hcap, bcInputFits, hmsg, DSHybridState.recordSenderInput,
      upsertAssoc, k01])
  let st₅ : DSHybridState 2 (List Bool) :=
    ⟨some [false], Function.update (fun _ => 0) 1 1, Function.update (fun _ => ∅) 1 {[false]}⟩
  obtain ⟨n₆, hc₆, hco₆, hcu₆, hpk₆, hr₆, hs₆, hy⟩ := euf_step_adv (r := 0) (stH' := st₅) (cs :=
    {⟨[false], [1]⟩}) hcap (by decide) hc₃ (hs₃ ▸ hs3p.1) (hs₃ ▸ hs3p.2.1) (hs₃ ▸ hs3p.2.2.2.1)
    (hs₃ ▸ hs3p.2.2.1) (by simp [dsRoundCompute, st₅, k01]) (by simpa using hmsg) hy
  let inb₆ := eufInbox S (msgCap κ) 1 (n₆.getSession k01)
  let st₇ : DSHybridState 2 _ := ⟨some [false], Function.update st₅.nextRound 1 2,
    Function.update st₅.extracted 1 (extractNew inb₆ (st₅.extracted 1))⟩
  obtain ⟨n₈, hc₈, _, hcu₈, _, _, _, hy⟩ := euf_step_adv (r := 1) (stH' := st₇)
    (cs := relayNew 1 inb₆ (st₅.extracted 1)) hcap (by decide) hc₆ hco₆ hcu₆ hr₆ hpk₆
    (by simp [dsRoundCompute, lookup_upsertAssoc, st₇, st₅, inb₆, k01]) (fun _ hm =>
      (Finset.mem_image.mp hm).elim fun _ h => (congrArg SyncSigChain.msg h.2) ▸
        (Finset.mem_filter.mp (Finset.mem_filter.mp h.1).1).2) hy
  let st₉ : DSHybridState 2 _ := ⟨some [false], Function.update st₇.nextRound 1 3, Function.update
    st₇.extracted 1 (extractNew (eufInbox S (msgCap κ) 2 (n₈.getSession k01)) (st₇.extracted 1))⟩
  obtain ⟨n₉, hy⟩ := euf_step1_none (r := 2) (stH' := st₉) hcap hc₈ hcu₈
    (by simp [dsRoundCompute, lookup_upsertAssoc, st₉, st₇, k01]) hy
  have hme : [] ∈ st₉.extracted 1 := Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨⟨[], [1]⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨[], [⟨1, forge qk⟩]⟩, by
        simp only [verifiedInbox, Finset.mem_filter, SyncNetState.prevInbox, Finset.mem_union,
          one_ne_zero, ↓reduceIte, hs₆, hs₃, SyncSignedChain.verify_iff, taggedWordSig]
        exact ⟨.inr hs3p.2.2.2.2, by simp [SyncSignedChain.toChain, hpk₆, hver, qk]⟩, rfl⟩,
      Nat.zero_le _⟩, rfl⟩))
  have hdn : decideSingleton (st₉.extracted 1) = none := by
    cases hd : decideSingleton _ with | none => rfl | some _ => ?_
    exact absurd ((Finset.mem_singleton.mp (decideSingleton_eq_some_iff.mp hd ▸ hme)).trans
      (Finset.mem_singleton.mp (decideSingleton_eq_some_iff.mp hd ▸
        (by simp [st₉, st₇, st₅, extractNew] : [false] ∈ st₉.extracted 1))).symm) (by decide)
  have hy := euf_party (r := some (.delivered none)) hy (by
    simp only [multiDSHybrid, StateT.run, show (1 : Fin 2) ∉ C02 by decide, not_false_eq_true, hcap,
      bcInputFits, and_self, ↓reduceIte, lookup_upsertAssoc, Option.getD_some,
      DSHybridState.decided, hdn, show st₉.nextRound 1 = 3 by simp [st₉], k01]
    rfl)
  exact (Prod.mk.inj (mSupp_pure (EUF2M S cap msgCap κ) hy)).1

/-- Every simulator `Sim` fails `multiDSSigForgeTest` with probability `1` on `fMultiBCWord`. -/
theorem ucGame_fMultiBCWord_forgeTest_eq_pure_false {κ : ℕ} (cap msgCap : ℕ → ℕ)
    (Sim : ExecAdversary 2 (MultiBCInput 2) (BroadcastOutput (List Bool))
      (MultiBCBackQ 2) (BroadcastBackR 2 (List Bool))
      (RoutedNetQ 2 (MultiBCInput 2) (MultiDSSigFullNetQ 2))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR 2)))
    (forge : List Bool → List Bool) (aux : List Bool) :
    ucGame (fMultiBCWord 2 cap msgCap).toProtocol Sim
      (multiDSSigForgeTest forge aux) κ = PMF.pure false := by
  refine (PMF.map_id _).symm.trans (PMF.map_eq_pure_iff.mpr fun b hb => show b = _ from ?_)
  let M := IdealM cap msgCap Sim κ C02
  obtain ⟨s₀, hinit, _, hy⟩ := mem_support_eval_run M hb
  have hs₀F : s₀.2 = MultiBCState.init (cap κ) (msgCap κ) C02 :=
    mem_support_execMachine_ideal_init_of_pure rfl hinit
  have hstep {s} (hs : BroadcastStepRel (s₀.2.getSession k01) (s.2.getSession k01)) {α : Type}
      {p : ProbOracleComp EUF2Spec α} {fn : α → ProbOracleComp EUF2Spec Bool} {w}
      (hw : mSupp M (p >>= fn) s w) : ∃ x : α × M.State,
        BroadcastStepRel (s₀.2.getSession k01) (x.2.2.getSession k01) ∧ mSupp M (fn x.1) x.2 w :=
    let ⟨x, hx, hr⟩ := support_bind M hw
    ⟨x, hs.trans (multiBCStepRel_runFrom cap msgCap Sim κ C02 k01 p hx), hr⟩
  obtain ⟨_, hr, hy⟩ := hstep (SubmitLatchRel.refl _ _ _ _) hy
  obtain ⟨⟨rpk, _⟩, hr, hy⟩ := hstep hr hy
  rcases rpk with _ | (_ | (_ | (_ | (_ | ((_ | _) | _ | _ | _))))) <;>
    try exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).1
  iterate 7 obtain ⟨_, hr, hy⟩ := hstep hr hy
  obtain ⟨⟨_, _⟩, hp, hy⟩ := support_bind M hy
  obtain ⟨rfl, -⟩ := Prod.mk.inj (mSupp_pure M hy)
  rw [decide_eq_false_iff_not]
  rintro rfl
  obtain ⟨⟨_, hv, he⟩, -⟩ := multiBC_poll_some cap msgCap Sim κ k01 hp
  obtain ⟨_, -, rfl⟩ := hr.honest_outcome_of_none
    (by simp [hs₀F, MultiBCState.getSession, MultiBCState.init, MultiBCState.initSession, C02])
    (by simp [hs₀F, MultiBCState.getSession, MultiBCState.init, MultiBCState.initSession, C02]) hv
  cases he

/-- Refutes `ucWithinCalls` at `n = 2, t = 1` for every `S` (`0 < cap κ`, `1 ≤ msgCap κ`, `10 ≤ qZ`,
`ε κ qZ < 1`) against every simulator `Sim` (unbounded local computation). -/
theorem not_multiDSWordOfEUFCMA_indistinguishableWithin_ucWithinCalls {κ qZ : ℕ}
    (S : WordSignatureScheme) (cap msgCap : ℕ → ℕ)
    (Sim : ExecAdversary 2 (MultiBCInput 2) (BroadcastOutput (List Bool))
      (MultiBCBackQ 2) (BroadcastBackR 2 (List Bool))
      (RoutedNetQ 2 (MultiBCInput 2) (MultiDSSigFullNetQ 2))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR 2)))
    {ε : ℕ → ℕ → ℝ≥0} (hcap : 0 < cap κ) (hmsg : 1 ≤ msgCap κ) (hq : 10 ≤ qZ) (hε : ε κ qZ < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (multiDSWordProtocolOfEUFCMA S 2 1 cap msgCap))
      (ucGame (fMultiBCWord 2 cap msgCap).toProtocol Sim)
      (fun κ q test => DSThresholdWithin 1 κ q test ∧ ucWithinCalls κ q test) ε := by
  classical
  let forge (pk : List Bool) := if h : ∃ sk, (pk, sk) ∈ (S.keyGen κ).eval.support then
    (PMF.support_nonempty (S.sign h.choose (tagSyncSigMsg k01 [])).eval).choose else []
  have hforge : ∀ pk sk, (pk, sk) ∈ (S.keyGen κ).eval.support →
      S.verify pk (tagSyncSigMsg ⟨(0 : ℕ), (1 : Fin 2)⟩ []) (forge pk) = true := fun pk sk hkp => by
    have hex : ∃ sk', (pk, sk') ∈ (S.keyGen κ).eval.support := ⟨sk, hkp⟩
    simp only [forge, dite_eq_left hex]
    exact S.verify_sign κ pk hex.choose hex.choose_spec _ _ (PMF.support_nonempty _).choose_spec
  exact Game.IndistinguishableWithin.not_of_pure_true_and_ideal_le (c := 0)
    (ucDummyGame_multiDSWordOfEUFCMA_forgeTest_eq_pure_true S cap msgCap forge [] hcap hmsg hforge)
    (by simp [ucGame_fMultiBCWord_forgeTest_eq_pure_false cap msgCap Sim forge []])
    ⟨.inl (by simp [multiDSSigForgeTest]),
      (multiDSSigForgeTest_ucWithinCalls forge [] κ).mono hq⟩ (by simpa only [tsub_zero] using hε)

/-! ### Inline boundary and separation witnesses -/

private def alwaysAcceptSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (Turing.MultiTapeTM.ComputableInPolyTime.const (([], []) : List Bool × _)).isPPTOn
  sign_ppt := (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  verify_polyTime := Turing.MultiTapeTM.ComputableInPolyTime.const true
  verify_sign _ _ _ _ _ _ _ := rfl

/-- Boundary/budget witnesses: `n = 0`, `t = 2` on `n = 3`, `cap = 0`, `2` vs. `1` bounds. -/
private example (A : ExecAdversary 0 (DSIn 0) DSOut (MultiDSSigFullNetQ 0) (DSSigFullNetR 0)
    Empty Empty) :
    Game.IndistinguishableWithin (ucGame (multiDSWordProtocolOfEUFCMA alwaysAcceptSig 0 0 cap1 cap0)
      A) (ucGame (fMultiBCWord 0 cap1 cap0).toProtocol (compSim (multiDSWordSimOfEUFCMA
        alwaysAcceptSig 0 0 cap1 cap0) A)) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (ucDummyGame (multiDSWordProtocol 3 2 cap1 cap0))
      (ucGame (fMultiBCWord 3 cap1 cap0).toProtocol (multiDSWordSim 3 2 cap1 cap0)) ucWithinCalls
      (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (ucGame (multiDSWordProtocol 3 0 cap0 cap0) (dummyAdversary 3 _ _))
      (ucGame (fMultiBCWord 3 cap0 cap0).toProtocol (compSim (multiDSWordSim 3 0 cap0 cap0)
        (dummyAdversary 3 _ _))) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    ¬ (multiDSHybrid 2 0 cap1 cap0 0 {0}).IsExtQueryBounded 1 ∧
    ¬ (multiDSWordSimOfEUFCMA alwaysAcceptSig 2 0 cap1 cap0 0 {0}).IsExtQueryBounded 1 ∧
    (multiDSHybrid 2 0 cap1 cap0 0 Finset.univ).IsBounded 0 ∧
    (multiDSWordSim 2 0 cap0 cap0 0 {0}).IsBounded 0 :=
  ⟨(multiDSWordOfEUFCMA_empty_or_univ_indistinguishableWithin alwaysAcceptSig 0 cap1 cap0
      A).of_within (fun _ _ => ()) fun _ _ t _ => .inl (Subsingleton.elim t.corrupted ∅),
    multiDSWord_indistinguishableWithin_dummy (n := 3) cap1 cap0,
    (multiDSWord_indistinguishableWithin_of_cap_zero (n := 3) 0 cap0 cap0 _).of_within
      (fun _ _ => ()) fun _ _ _ _ => rfl,
    not_isExtQueryBounded_one_multiDSHybrid 2 0 cap1 cap0 0 (by decide) (by decide),
    not_isExtQueryBounded_one_multiDSWordSimOfEUFCMA alwaysAcceptSig 2 0 cap1 cap0 0 (by decide)
      (by decide), multiDSHybrid_isBounded_zero 2 0 cap1 cap0 0 (.inr rfl),
    multiDSWordSim_isBounded_zero 2 0 cap0 cap0 0 (.inl rfl)⟩

/-- Threshold sharpness (`n = 3, C = {0}, msgCap = 0`): `t = 0` fails on `{0}` at `qZ = 8`,
`t = 1` = `0`. -/
private example (Sim : MSim 3 (DSAdvQ 3) (DSAdvR 3)) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (multiDSWordProtocol 3 0 cap1 cap0))
      (ucGame (fMultiBCWord 3 cap1 cap0).toProtocol Sim)
      (fun κ q test => test.corrupted = {0} ∧ ucWithinCalls κ q test) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    Game.IndistinguishableWithin (ucDummyGame (multiDSWordProtocol 3 0 cap1 cap0))
      (ucGame (fMultiBCWord 3 cap1 cap0).toProtocol Sim)
      (fun κ (_ : Unit) test => ucWithinCalls κ 0 test) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (ucDummyGame (multiDSWordProtocol 3 1 cap1 cap0))
      (ucGame (fMultiBCWord 3 cap1 cap0).toProtocol (multiDSWordSim 3 1 cap1 cap0))
      (fun _ (_ : Unit) test => test.corrupted = {0}) (fun _ _ => 0) :=
  ⟨not_multiDSWord_indistinguishableWithin_ucWithinCalls_of_lt_card (κ := 0) (qZ := 8) cap1 cap0 Sim
      ({0} : Finset (Fin 3)) (by decide) (by decide) (by decide) (by decide) (by norm_num),
    fun κ _ test h0 => by
      dsimp only [ucDummyGame, ucGame, exec]
      rw [Machine.eval_run_eq_of_isQueryBounded_zero _ (IdealM cap1 cap0 Sim κ test.corrupted)
        (ext_le_total h0), Game.advantage_self],
    (multiDSWord_indistinguishableWithin_dummy_of_card_le (n := 3) 1 cap1 cap0).of_within
      (fun _ _ => ()) fun _ _ _ h => .inl (h ▸ by decide)⟩

/-- EUF-CMA transfer & broken-signature witness (`n = 2, t = 1`, `C = ∅ ∨ Finset.univ` = `0`). -/
private example (S : WordSignatureScheme) :
    ¬ Game.SuccWithin (fun F κ => (S.eufCmaGame F κ).eval) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    Game.IndistinguishableWithin (ucGame (multiDSWordProtocolOfEUFCMA alwaysAcceptSig 2 1 cap1 cap1)
      (dummyAdversary 2 _ _)) (ucGame (fMultiBCWord 2 cap1 cap1).toProtocol (compSim
        (multiDSWordSimOfEUFCMA alwaysAcceptSig 2 1 cap1 cap1) (dummyAdversary 2 _ _)))
      (fun _ (_ : Unit) test => test.corrupted = ∅ ∨ test.corrupted = Finset.univ) (fun _ _ => 0) :=
  ⟨fun hEuf => not_multiDSWordOfEUFCMA_indistinguishableWithin_ucWithinCalls (κ := 0) (qZ := 10) S
      cap1 cap1 (compSim (multiDSWordSimOfEUFCMA S 2 1 cap1 cap1) (dummyAdversary 2 _ _))
      (by decide) (by decide) (by decide) (by norm_num)
      (multiDSWordOfEUFCMA_indistinguishableWithin_of_eufCma_of_reduction_within (n := 2) S 1 cap1
        cap1 (dummyAdversary 2 _ _) (WithinUC := ucWithinCalls) (mapRes := fun _ _ => ()) hEuf
        fun _ _ _ _ _ _ _ _ => trivial),
    multiDSWordOfEUFCMA_empty_or_univ_indistinguishableWithin alwaysAcceptSig 1 cap1 cap1 _⟩

end Cslib.Crypto.Protocols.UC.DolevStrong

end
