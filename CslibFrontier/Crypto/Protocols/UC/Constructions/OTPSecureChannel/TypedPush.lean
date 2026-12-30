/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics (`UC.TypedPush`) Lift of the One-Time-Pad Secure Channel

Lifts the fixed-two-party (`Fin 2`), single-session, single-message, static-corruption,
`(fke, fauth)`-hybrid one-time-pad secure channel (`padHybridProtocol P` realizing
`(fsmt P.msgDom).toProtocol` via `padSim P` and `padSimClean P`) into
`TypedPush.ucTypedPushSystem`. Original library results (no cited theorem; background:
[Canetti2020], Canetti–Krawczyk 2002).

## Model and scope

* **Embedded pull-to-push model (not ITM UC):** quantifies over `TypedPush.ucAdvComp` and
  `TypedPush.ucEnvComp` in `TypedPush.ucTypedPushSystem` (`Fin 2`, single-session, single-message,
  static-corruption, fixed-domain, queried-backdoor `(fke, fauth)`-hybrid). Native
  `TypedPush.PushComponent`/`TypedPush.EnvComponent`, multi-message/dynamic sessions, adaptive
  corruptions, and [Canetti2020] ITM UC are out of scope (for native call-bounded emulation, apply
  `TypedPush.pushEmulatesWithin_of_ucEmulatesWithin` to `padHybrid_realizesWithin`).
* **Exact budget & omitted wrappers:** `padFetch` runs only when `0 ∉ C ∧ 1 ∈ C` while
  `PadSimState.flush` delivers only when `1 ∉ C`, giving exact `padSimExtBound C` (`3` for `∅`, `4`
  for `{0}`/`{1}`, `1` for `{0, 1}`; vs. `6` in `padSimWith_isBounded`), with no `gen` bound.
  Completion and sampling budgets follow from `TypedPush.eval_run_ucTypedPushSystem_none_eq_zero`
  and `TypedPush.isQueryBounded_run_ucTypedPushSystem`. Standalone realization uses only
  `PadScheme.secrecy` (no hardness assumption); obtain `Computational.Close` via
  `Computational.Close.of_eval_eq` and zero TV distance via `CloseTo.refl` (no weakened wrappers).
* **Strict-PPT & fuel boundaries:** PPT lifts transfer `IsPPT encBool` via `IsPPT.congr` from pull
  `UC.exec` (not a TM running `TypedPush`) under explicit query bounds, with no PPT bound on
  `PadScheme.keyGen` or fuel computability. `ucPullBridgeFuel bZ 1` (real) and
  `ucPullBridgeFuel bZ (padSimExtBound {0, 1})` (ideal) are exact. At `C = {0}`, `10 * r + 13` is
  exact on `3 + r` queries (refuting `ucPullBridgeFuel (3 + r) 3` for `r ≥ 7`);
  `ucPullBridgeFuel bZ 3` and `ucPullBridgeFuel bZ 4` are not claimed tight at `bZ = 1` from init.

## Main definitions

* `padSimExtBound`: exact per-corruption simulator external-query bound.
* `padAdvSeqEnv`: deterministic probe issuing a list of adversary queries and deciding true.

## Main results

* `padSimWith_isExtQueryBounded_iff`, `padSimCleanWith_isExtQueryBounded_iff`: exact query bounds.
* `eval_exec_pad_typedPush_eq`, `eval_exec_pad_dummy_typedPush_eq`,
  `padHybrid_typedPush_indistinguishableWithin`: exact output-law equality and concrete realization.
* `padComposeSim_isExtQueryBounded`, `padCompose_typedPush_indistinguishableWithin`: composed
  simulator budget and modular two-subroutine composition with unit per-session query scaling.
* `isPPT_exec_pad_typedPush_execCut`, `isPPT_exec_pad_dummy_typedPush_execCut`,
  `pad_execCut_trans_typedPush_close`: execution-capped strict-PPT lifts and witness chaining.
* `succProbability_padHybrid_honestDeliver_typedPush_eq_one`: honest-run completeness.
* `pad_typedPush_real_fuel_sharpness`, `pad_typedPush_ideal_corruptBoth_fuel_sharpness`,
  `pad_typedPush_ideal_corruptSender_fuel_sharpness`: single-step fuel-timeout sharpness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 and §4.
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM hiding runFrom runFrom_add
open TypedPush hiding exec
open scoped NNReal Cslib.Crypto.Protocols.UC

private abbrev PadSimAdv := ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
  PadRealQ PadRealR
private abbrev PadEnv := Environment 2 SmtInput (List Bool) PadRealQ PadRealR
private abbrev PadEnvCont := Option (UCEnvCont 2 SmtInput (List Bool) PadRealQ PadRealR)
private abbrev PadSched (NQ NR : Type) := SchedulerState
  (ucEnvSig 2 SmtInput (List Bool) PadRealQ PadRealR)
  (ucNodeSig 2 SmtInput (List Bool) NQ NR PadRealQ PadRealR)

/-! ### 1. Exact per-corruption simulator external-query budget -/

/-- Exact worst-case per-activation external-query count of `padSimWith` and `padSimCleanWith` for
static corruption set `C`: `3` for `∅`, `4` for `{0}` and `{1}`, and `1` for `{0, 1}`. -/
@[expose] def padSimExtBound (C : Finset (Fin 2)) : ℕ :=
  if (0 : Fin 2) ∈ C then (if (1 : Fin 2) ∈ C then 1 else 4)
  else (if (1 : Fin 2) ∈ C then 4 else 3)

private def padSimCont (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
    (s : PadSimState) (rr : RoutedNetR (List Bool) SmtStatus) := do
  let st := padStatus rr
  let s₁ := s.observe C st
  let got ← padFetch (s₁.needsCt C st && decide ((1 : Fin 2) ∈ C))
  let c ← ProbOracleComp.sample
    (if s₁.needsCt C st && decide ((1 : Fin 2) ∉ C) then gen κ else pure [])
  let y ← ProbOracleComp.sample ((s₁.materialise P κ C (s₁.needsCt C st) got c).stepSub P C j a)
  queryNetAll (y.2.flush P κ C)
  pure ((.inr (.inr ⟨j, y.1⟩) : PadRealR), y.2)

private theorem padSimCont_noFetch (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) (j : Fin 2) (a) (s : PadSimState) (st : SmtStatus)
    (hno : (s.observe C st).needsCt C st = false) : let y := (s.observe C st).stepSubP P C j a
    padSimCont P gen κ C j a s (.inr st) =
      queryNetAll (y.2.flush P κ C) >>= fun _ => pure ((.inr (.inr ⟨j, y.1⟩) : PadRealR), y.2) := by
  simp only [padSimCont, padStatus, hno, Bool.false_and, padFetch, Bool.false_eq_true, ↓reduceIte,
    pure_bind, ProbOracleComp.sample_pure, PadSimState.materialise, PadSimState.stepSub_eq_pure]

private theorem padSimWith_isExtQueryBounded (P : PadScheme) (gen : ℕ → ProbComp (List Bool))
    (κ : ℕ) (C : Finset (Fin 2)) : (padSimWith P gen κ C).IsExtQueryBounded (padSimExtBound C) := by
  rintro (_ | ⟨⟩ | ⟨j, a⟩) s <;> try exact .pure _ _
  have hbd (b : Bool) (t : PadSimState) :
      1 + (if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C ∧ b = true then 2 else 0) +
        (t.flush P κ C).length ≤ padSimExtBound C := by
    by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> cases b <;>
      cases ho : t.ke.out0 <;> cases hd : t.due <;> cases hk : t.ke.key <;>
      cases hm : t.auth.slot.msg <;>
      simp [PadSimState.flush, padSimExtBound, h0, h1, ho, hd, hk, hm]
  have hpos := hbd false s
  refine (ProbOracleComp.isCostBounded_query_map_bind (cost := fun _ => 1)
    (n := padSimExtBound C - 1) fun st => ?_).mono (by omega)
  let nc := (s.observe C st).needsCt C st
  let fb := if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C ∧ nc = true then 2 else 0
  have hfb : 1 + fb ≤ padSimExtBound C := (Nat.le_add_right _ _).trans (hbd nc s)
  have hfetch : ProbOracleComp.IsQueryBounded (padFetch (nc && decide ((1 : Fin 2) ∈ C))) fb := by
    unfold padFetch
    by_cases hf : (nc && decide ((1 : Fin 2) ∈ C)) = true
    · obtain ⟨hn, h1⟩ := Bool.and_eq_true_iff.mp hf
      obtain ⟨⟨h0, _⟩, _⟩ : ((0 : Fin 2) ∉ C ∧ _) ∧ _ := by
        simpa only [nc, PadSimState.needsCt, Bool.and_eq_true, decide_eq_true_eq] using hn
      simp only [fb, h0, of_decide_eq_true h1, hn, not_false_eq_true, and_self, ↓reduceIte]
      exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · have hnot : ¬ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C ∧ nc = true) :=
        fun ⟨_, h1, hn⟩ => hf (by simp [hn, h1])
      simpa only [fb, hf, hnot, Bool.false_eq_true, ↓reduceIte] using .pure _ 0
  refine (hfetch.bind (m := padSimExtBound C - 1 - fb) fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun y => ?_).mono (by omega)
  have := hbd nc y.2
  exact (((isQueryBounded_queryNetAll (R := RoutedNetR (List Bool) SmtStatus)
    (y.2.flush P κ C)).of_le (cost' := Sum.elim (fun _ => 0) fun _ => 1)
    fun u => by cases u <;> simp).bind_pure).mono (by omega)

private theorem length_le_of_queryNetAll_bounded {Q R α : Type} (r₀ : R) (qs : List Q)
    {k : Unit → ProbOracleComp (netSpec Q R) α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (queryNetAll qs >>= k) n) : qs.length ≤ n := by
  induction qs generalizing n with
  | nil => exact Nat.zero_le n
  | cons _ _ ih =>
    simp only [queryNetAll, List.foldlM_cons, bind_assoc, bind_map_left] at h
    obtain ⟨h1, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have := ih (hc r₀)
    simp only [Sum.elim_inr, List.length_cons] at h1 this ⊢
    omega

private theorem le_of_padSimCleanWith_isExtQueryBounded (P : PadScheme)
    (gen : ℕ → ProbComp (List Bool)) (κ : ℕ) (C : Finset (Fin 2)) {t : ℕ}
    (h : (padSimCleanWith P gen κ C).IsExtQueryBounded t) : padSimExtBound C ≤ t := by
  obtain ⟨k, hk⟩ := (P.keyGen κ).eval.support_nonempty
  obtain ⟨c, hc⟩ := (P.ctGen κ).eval.support_nonempty
  have hfirst (s : PadSimState) (hs : s.clean P κ C = s) : 1 ≤ t ∧ ∀ rr,
      ProbOracleComp.IsQueryBounded (padSimCont P gen κ C 0 (.inr .status) s rr) (t - 1) := by
    have hq : ProbOracleComp.IsQueryBounded
        (((padSimWith P gen κ C).handle (.inr (.sub 0 (.inr .status)))).run (s.clean P κ C)) t :=
      h (.inr (.sub 0 (.inr .status))) s
    rw [hs] at hq
    dsimp only [padSimWith, StateT.run] at hq
    rw [bind_map_left] at hq
    exact OracleComp.IsCostBounded.liftBind_iff.mp hq
  have hno (s : PadSimState) (hs : s.clean P κ C = s) :
      1 + ((s.observe C ⟨false, false, false⟩).flush P κ C).length ≤ t := by
    obtain ⟨ht, hcont⟩ := hfirst s hs
    have hrem := hcont (.inr ⟨false, false, false⟩)
    rw [padSimCont_noFetch _ _ _ _ _ _ _ _ (by simp [PadSimState.needsCt])] at hrem
    have hl : ((s.observe C ⟨false, false, false⟩).flush P κ C).length ≤ t - 1 :=
      length_le_of_queryNetAll_bounded (.inl none) _ hrem
    omega
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
  · have := (hfirst (PadSimState.initial κ C)
      (by simp [PadSimState.clean, PadSimState.initial, Finset.ne_empty_of_mem h0])).1
    simpa only [padSimExtBound, h0, h1, ↓reduceIte]
  · have hl := hno ⟨⟨κ, ⟨some c, true⟩⟩, ⟨κ, true, some k, false, false, false, true⟩⟩
      (by simp [PadSimState.clean, Finset.ne_empty_of_mem h0, P.keyGen_dom κ k hk,
        P.ctGen_dom κ c hc])
    simpa [padSimExtBound, PadSimState.observe, PadSimState.flush, PadSimState.due, h0, h1] using hl
  · obtain ⟨ht, hc1⟩ := hfirst ⟨⟨κ, {}⟩, ⟨κ, true, some k, false, false, true, false⟩⟩
      (by simp [PadSimState.clean, Finset.ne_empty_of_mem h1, P.keyGen_dom κ k hk])
    have hrem := hc1 (.inr ⟨true, true, false⟩)
    simp only [padSimCont, padStatus, PadSimState.observe, PadSimState.needsCt, h0, h1,
      not_false_eq_true, not_true_eq_false, decide_true, decide_false, Bool.and_self,
      Bool.and_false, padFetch, ↓reduceIte, Bool.false_eq_true, ProbOracleComp.sample_pure,
      pure_bind, PadSimState.stepSub_eq_pure] at hrem
    obtain ⟨h2, hc2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hrem
    obtain ⟨h3, hc3⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hc2 (.inl none))
    have hl : 1 ≤ t - 1 - 1 - 1 := by
      simpa [padOutput, otp_channel_simps, h0, h1] using
        length_le_of_queryNetAll_bounded (.inl none) _ (hc3 (.inl none))
    simp only [Sum.elim_inr, padSimExtBound, h0, h1, ↓reduceIte] at h2 h3 ⊢
    omega
  · have hC : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    have hl := hno ⟨⟨κ, ⟨some c, true⟩⟩, ⟨κ, false, some [], false, false, true, true⟩⟩
      (by simp [PadSimState.clean, hC, P.ctGen_dom κ c hc])
    simpa [padSimExtBound, PadSimState.observe, PadSimState.flush, PadSimState.due, h0, h1] using hl

/-- Exact per-activation external-query bound for `padSimWith P gen κ C`, with no bound on `gen`. -/
theorem padSimWith_isExtQueryBounded_iff (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) (t : ℕ) : (padSimWith P gen κ C).IsExtQueryBounded t ↔
      padSimExtBound C ≤ t :=
  ⟨fun h => le_of_padSimCleanWith_isExtQueryBounded P gen κ C fun q s => h q (s.clean P κ C),
    (padSimWith_isExtQueryBounded P gen κ C).mono⟩

/-- Exact per-activation external-query bound for sanitized `padSimCleanWith P gen κ C`, witnessed
on `PadSimState.clean`-fixed states for all `P, gen, κ, C`. -/
theorem padSimCleanWith_isExtQueryBounded_iff (P : PadScheme) (gen : ℕ → ProbComp (List Bool))
    (κ : ℕ) (C : Finset (Fin 2)) (t : ℕ) :
    (padSimCleanWith P gen κ C).IsExtQueryBounded t ↔ padSimExtBound C ≤ t :=
  ⟨le_of_padSimCleanWith_isExtQueryBounded P gen κ C,
    fun ht q s => (padSimWith_isExtQueryBounded P gen κ C q (s.clean P κ C)).mono ht⟩

/-! ### 2. Exact pull-to-push transfer and concrete `Game.IndistinguishableWithin` -/

private theorem padSim_or_clean_ext (P : PadScheme) {S : PadSimAdv}
    (hS : S = padSim P ∨ S = padSimClean P) (κ : ℕ) (C : Finset (Fin 2)) :
    (S κ C).IsExtQueryBounded (padSimExtBound C) :=
  hS.elim (fun h => h ▸ padSimWith_isExtQueryBounded P P.ctGen κ C)
    (fun h => h ▸ (padSimCleanWith_isExtQueryBounded_iff P P.ctGen κ C _).mpr le_rfl)

/-- Exact `PMF Bool` equality between embedded real `(padHybridProtocol P, A)` and ideal
`(fsmt P.msgDom, compSim S A)` runs for `S ∈ {padSim P, padSimClean P}` at the tight
`padSimExtBound C` threshold. Obtain `Computational.Close` via `Computational.Close.of_eval_eq`. -/
theorem eval_exec_pad_typedPush_eq (P : PadScheme) {Q R : Type}
    {S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR}
    (hS : S = padSim P ∨ S = padSimClean P)
    (A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) Q R) (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * padSimExtBound C) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (padHybridProtocol P) A C Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fsmt P.msgDom).toProtocol (compSim S A) C Z κ)
        z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem (padHybridProtocol P) A C Z κ z hZ hA hfuelR,
    eval_exec_ucTypedPushSystem (fsmt P.msgDom).toProtocol (compSim S A) C Z κ z hZ
      (hA.comp (padSim_or_clean_ext P hS κ C)) hfuelI]
  rcases hS with rfl | rfl
  · rw [exec_eq_exec_dummy, eval_exec_pad_eq, exec_compSim]
  · exact eval_exec_padProtocol_eq_padSimClean P A C Z κ z

/-- Exact `PMF Bool` equality for `dummyAdversary` directly against `padSim P` or `padSimClean P`
(without `compSim`). Obtain `Computational.Close` via `Computational.Close.of_eval_eq`. -/
theorem eval_exec_pad_dummy_typedPush_eq (P : PadScheme)
    {S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR}
    (hS : S = padSim P ∨ S = padSimClean P) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) (κ : ℕ) (z : List Bool)
    {bZ fuelR fuelI : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (padSimExtBound C) ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (padHybridProtocol P)
        (dummyAdversary 2 PadRealQ PadRealR) C Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fsmt P.msgDom).toProtocol S C Z κ) z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem (padHybridProtocol P) (dummyAdversary 2 PadRealQ PadRealR) C Z κ z
      hZ (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPushSystem (fsmt P.msgDom).toProtocol S C Z κ z hZ
      (padSim_or_clean_ext P hS κ C) hfuelI]
  rcases hS with rfl | rfl
  · exact eval_exec_pad_eq P C Z κ z
  · exact (eval_exec_pad_eq P C Z κ z).trans (eval_exec_padSimCleanWith_eq P P.ctGen C Z κ z).symm

/-- Concrete zero-error `Game.IndistinguishableWithin` realization of `fsmt P.msgDom` by
`padHybridProtocol P` in `ucTypedPushGame` under per-test external-query bounds. -/
theorem padHybrid_typedPush_indistinguishableWithin (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R)
    {Resource : Type*} {Within : ℕ → Resource → UCTest 2 SmtInput (List Bool) Q R → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} (hsuff : ∀ κ r test, Within κ r test → ∃ bZ tA,
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuelR κ test.aux ∧
        ucPullBridgeFuel bZ (tA * padSimExtBound test.corrupted) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (padHybridProtocol P) A fuelR)
      (ucTypedPushGame (fsmt P.msgDom).toProtocol (compSim (padSim P) A) fuelI)
      Within (fun _ _ => 0) := fun κ r test hw => by
  obtain ⟨bZ, tA, hZ, hA, hfR, hfI⟩ := hsuff κ r test hw
  dsimp only [ucTypedPushGame, typedPushGame]
  rw [eval_exec_pad_typedPush_eq P (.inl rfl) A test.corrupted test.env κ test.aux hZ hA hfR hfI,
    Game.advantage_self]

/-! ### 3. Modular `(fke, fauth)` composition under external-query bounds -/

/-- Tight per-activation external-query budget `tS * padSimExtBound C` for
`compSim (padSim P) (hetMultiHybridSim S)` (including `0` at `tS = 0`), with no `P.ctGen` bound. -/
theorem padComposeSim_isExtQueryBounded (P : PadScheme) {NQ NR : Fin 2 → Type}
    {S : (j : Fin 2) →
      Adversary 2 (RoutedNetQ 2 (padSubIn j) (NQ j)) (RoutedNetR (padSubOut j) (NR j))
        (RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (RoutedNetR (padSubOut j) (padSubBackR j))}
    {κ tS : ℕ} {C : Finset (Fin 2)} (hS : ∀ j, (S j κ C).IsExtQueryBounded tS) :
    ((compSim (padSim P) (hetMultiHybridSim S)) κ C).IsExtQueryBounded (tS * padSimExtBound C) := by
  rw [hetMultiHybridSim_eq_pkg]
  rintro (_ | ⟨⟩ | ⟨j, sq⟩) ⟨sM, sP⟩ <;> try exact .pure _ _
  rw [Nat.mul_comm]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isExtQueryBounded_runFrom (padSimWith_isExtQueryBounded P P.ctGen κ C) ?_ sP)
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS j sq (sM j))).interpret fun
    | .inl k => .query (Sum.inl k)
    | .inr q => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (by exact ProbOracleComp.IsQueryBounded.query _)

private theorem padSessionHopEnv_isQueryBounded (P : PadScheme) {NQ NR : Fin 2 → Type}
    (π : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j)) (S)
    (C : Finset (Fin 2)) (Z) (j₀ : Fin 2) {κ qZ : ℕ} {z : List Bool}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) qZ) :
    ProbOracleComp.IsQueryBounded
      (hetSessionHopEnv C (padProtocol P) π (padSubProtocols P) S Z j₀ κ z) qZ := by
  let cSub : HetSubSessionCall 2 2 padSubIn → ℕ := fun c => if c.session = j₀ then 1 else 0
  let cSess : ((j : Fin 2) × ((Fin 2 × padSubIn j) ⊕ RoutedNetQ 2 (padSubIn j) (NQ j))) → ℕ :=
    fun q => if q.1 = j₀ then 1 else 0
  have hsum : (0 + cSub ⟨1, 0, .recv⟩) + cSub ⟨0, 0, ()⟩ ≤ 1 := by fin_cases j₀ <;> decide
  have hparty (i : Fin 2) (x : SmtInput) (s : PadState) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cSess)
        (liftHetMultiParty (NQ := fun j => RoutedNetQ 2 (padSubIn j) (NQ j))
          (NR := fun j => RoutedNetR (padSubOut j) (NR j))
          (((padProtocol P κ C).handle (.inl (i, x))).run s)) 1 := by
    refine OracleComp.IsCostBounded.interpret (cost := Sum.elim (fun _ => 0) cSub)
      (fun | .inl k => .query (Sum.inl k)
           | .inr c => ProbOracleComp.isCostBounded_query cSess
               ⟨c.session, Sum.inl (c.party, c.input)⟩) ?_
    dsimp only [padProtocol, StateT.run]
    split_ifs <;> try exact .pure _ 1
    · refine (ProbOracleComp.isCostBounded_query_bind (cost := cSub)
        (n := 0 + cSub ⟨1, 0, .recv⟩) fun r => ?_).mono hsum
      cases r <;> cases ((s.clean P κ).record P κ x).pending <;> first | exact .pure _ _ |
        exact ProbOracleComp.isCostBounded_query_bind (cost := cSub) fun _ => .pure _ 0
    · exact (ProbOracleComp.isCostBounded_query_bind (cost := cSub) fun _ =>
        ProbOracleComp.isCostBounded_query_bind (cost := cSub) fun _ => .pure _ 0).mono hsum
  have hwrap : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cSess)
      (((routeCorrupt C (pkgMultiHybridWrap (hetReplyPkg 2 padSubOut NR).inj
        (padProtocol P κ C))).handle q).run s) 1 := by
    rintro (⟨i, x⟩ | ⟨i, x⟩ | ⟨⟩ | ⟨j, sq⟩) s
    · dsimp only [routeCorrupt]
      split_ifs <;> first | exact .pure _ 1 | exact hparty i x s
    · dsimp only [routeCorrupt, routeNet]
      split_ifs <;> first | exact .pure _ 1 | exact (hparty i x s).bind_pure
    · exact .pure _ 1
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((ProbOracleComp.isCostBounded_query cSess ⟨j, Sum.inr sq⟩).mono
          (show (if j = j₀ then 1 else 0) ≤ 1 by split_ifs <;> omega))).bind_pure.bind_pure
  have habs := ProbOracleComp.isCostBounded_sample_bind (s := (pure {} : ProbComp PadState))
    fun s => ProbOracleComp.IsCostBounded.run_interpret_map_fst hwrap hZ s
  rw [hetSessionHopEnv_apply, SSP.hybridDistinguisherDep, Machine.link]
  refine ProbOracleComp.isCostBounded_sample_bind fun r =>
    ProbOracleComp.IsCostBounded.run_interpret_map_fst (cost := cSess) (cost' := fun _ => 1)
      (fun ⟨j, e⟩ _ => ?_) habs r
  rcases eq_or_ne j j₀ with rfl | hj
  · simpa only [SSP.hybridReductionDep, StateT.run, cSess, ↓reduceDIte, ↓reduceIte,
      OracleComp.isCostBounded_map_iff] using ProbOracleComp.IsQueryBounded.query e
  · simpa only [SSP.hybridReductionDep, StateT.run, cSess, hj, ↓reduceDIte, ↓reduceIte,
      OracleComp.isCostBounded_map_iff] using ProbOracleComp.IsQueryBounded.sample _

/-- Concrete modular `(fke, fauth)` composition for `padProtocol P` in `ucTypedPushGame` under
external-query bounds only (no call bounds on `π`, `P.keyGen`, or `P.ctGen`; local computation is
unbounded), with unit-scaled per-session hop budget `max (tA κ r) 1 * bZ κ r`. -/
theorem padCompose_typedPush_indistinguishableWithin (P : PadScheme) {NQ NR : Fin 2 → Type}
    {Q R : Type} {Resource : Type*}
    {π : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j)}
    {S : (j : Fin 2) → Adversary 2 (RoutedNetQ 2 (padSubIn j) (NQ j))
      (RoutedNetR (padSubOut j) (NR j)) (RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      (RoutedNetR (padSubOut j) (padSubBackR j))} {ε : Fin 2 → ℕ → ℕ → ℝ≥0}
    (hReal : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (padSubProtocols P j)
      (S j)) (fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q) (ε j))
    (A : ExecAdversary 2 SmtInput (List Bool)
      (HetMultiNetQ 2 Unit fun j => RoutedNetQ 2 (padSubIn j) (NQ j))
      (Unit ⊕ ((j : Fin 2) × RoutedNetR (padSubOut j) (NR j))) Q R)
    {Within : ℕ → Resource → UCTest 2 SmtInput (List Bool) Q R → Prop}
    {bZ tA : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r) ∧
        (A κ test.corrupted).IsExtQueryBounded (tA κ r) ∧
        ∃ tS, (∀ j, (S j κ test.corrupted).IsExtQueryBounded tS) ∧
          ucPullBridgeFuel (bZ κ r) (tA κ r) ≤ fuelR κ test.aux ∧
          ucPullBridgeFuel (bZ κ r) (tA κ r * (tS * padSimExtBound test.corrupted)) ≤
            fuelI κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (composeHetFamily (padProtocol P) π) A fuelR)
      (ucTypedPushGame (fsmt P.msgDom).toProtocol
        (compSim (compSim (padSim P) (hetMultiHybridSim S)) A) fuelI)
      Within (fun κ r => ∑ j : Fin 2, ε j κ (max (tA κ r) 1 * bZ κ r)) := fun κ r test hw => by
  obtain ⟨hZ, hA, tS, hS, hfR, hfI⟩ := hsuff κ r test hw
  let Z' := absorbAdversary test.corrupted A test.env
  have hZ' : ProbOracleComp.IsQueryBounded (Z' κ test.aux) (max (tA κ r) 1 * bZ κ r) :=
    Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ
  rw [ucTypedPushGame_eq_ucGame _ A fuelR hZ hA hfR,
    ucTypedPushGame_eq_ucGame _ (compSim (compSim (padSim P) (hetMultiHybridSim S)) A) fuelI hZ
      (hA.comp (padComposeSim_isExtQueryBounded P hS)) hfI]
  dsimp only [ucGame]
  rw [exec_compSim, exec_compSim, ← eval_exec_pad_eq, ← exec_eq_exec_dummy,
    exec_eq_exec_dummy (composeHetFamily (padProtocol P) π)]
  exact (advantage_composeHetFamily_le_sum (padProtocol P) π (padSubProtocols P) S test.corrupted Z'
    κ test.aux).trans (Finset.sum_le_sum fun j _ => hReal j κ _ ⟨test.corrupted, _, test.aux⟩
      (padSessionHopEnv_isQueryBounded P π S test.corrupted Z' j hZ'))

/-! ### 4. Execution-capped (`Profile.execCut`) lifts -/

/-- Under `padExecCutSource P control` and explicit query/fuel schedules, both real and
`compSim (padSimClean P) A` ideal embedded `TypedPush.exec` output laws are `IsPPT encBool` (via
`IsPPT.congr`; no PPT bound on `P.keyGen`). Obtain `Computational.Close` via `Close.of_eval_eq`. -/
theorem isPPT_exec_pad_typedPush_execCut (P : PadScheme) (h : P.Efficient P.ctGen)
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R}
    (hA : (padExecCutSource P control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 SmtInput (List Bool) Q R}
    (hZ : (padExecCutSource P control).Tests smtParty control A C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * padSimExtBound C) ≤ fuelI κ z) :
    IsPPT encBool (fun κ z =>
        TypedPush.exec (ucTypedPushSystem (padHybridProtocol P) A C Z κ) z (fuelR κ z)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (fsmt P.msgDom).toProtocol
        (compSim (padSimClean P) A) C Z κ) z (fuelI κ z)) := by
  have hR := (isPPT_real_exec_pad_execCut P h hmsg control hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem (padHybridProtocol P) A C Z κ z
      (hZq κ z) (hAq κ) (hfuelR κ z)).symm
  exact ⟨hR, hR.congr fun κ z =>
    eval_exec_pad_typedPush_eq P (.inr rfl) A C Z κ z (hZq κ z) (hAq κ) (hfuelR κ z) (hfuelI κ z)⟩

/-- Dummy-adversary `Profile.execCut` strict-PPT output-law lift needing no source-side
`Computational.ExecCap` (only `Z.IsPPT smtParty padRealPort`) and no PPT bound on `P.keyGen`. -/
theorem isPPT_exec_pad_dummy_typedPush_execCut (P : PadScheme) (h : P.Efficient P.ctGen)
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool) (C : Finset (Fin 2))
    {Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR} (hZ : Z.IsPPT smtParty padRealPort)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (padSimExtBound C) ≤ fuelI κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (padHybridProtocol P)
        (dummyAdversary 2 PadRealQ PadRealR) C Z κ) z (fuelR κ z)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (fsmt P.msgDom).toProtocol
        (padSimClean P) C Z κ) z (fuelI κ z)) := by
  have hI₀ := (pad_execCut_dummy_witness P h).isPPT_ideal_exec (C := C) rfl (fun ht => ht.2)
    (WordPort.computable_partyIndex smtIn) (fsmt_isPPT hmsg).toProtocol ⟨hZ, trivial⟩
  have hI := hI₀.congr fun κ z => (eval_exec_ucTypedPushSystem (fsmt P.msgDom).toProtocol
    (padSimClean P) C Z κ z (hZq κ z) (padSim_or_clean_ext P (.inr rfl) κ C) (hfuelI κ z)).symm
  exact ⟨hI.congr fun κ z => (eval_exec_pad_dummy_typedPush_eq P (.inr rfl) C Z κ z
    (hZq κ z) (hfuelR κ z) (hfuelI κ z)).symm, hI⟩

/-- Asymptotic `Profile.execCut` chaining lift: composes a lower-layer `Computational.Witness` into
`padExecCutSource P control` with `pad_execCut_witness`, yielding `padExecCutTarget` eligibility,
test carry, and `Computational.Close` between embedded runs at independent fuel schedules. -/
theorem pad_execCut_trans_typedPush_close (P : PadScheme) (h : P.Efficient P.ctGen)
    {N₁ R₁ Q R : Type} (control : WordPort Q R)
    {src : Computational.Profile 2 SmtInput (List Bool) N₁ R₁ Q R}
    {X : Protocol 2 SmtInput (List Bool) N₁ R₁} {A : ExecAdversary 2 SmtInput (List Bool) N₁ R₁ Q R}
    {S₁ : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R}
    (w : Computational.Witness smtParty control src (padExecCutSource P control)
      X (padHybridProtocol P) A S₁) (C : Finset (Fin 2))
    {Z : Environment 2 SmtInput (List Bool) Q R} (hZ : src.Tests smtParty control A C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ)) (hSq : ∀ κ, (S₁ κ C).IsExtQueryBounded (tS κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ * padSimExtBound C) ≤ fuelI κ z) :
    (padExecCutTarget P control).Eligible control (compSim (padSimClean P) S₁) ∧
      (padExecCutTarget P control).Tests smtParty control (compSim (padSimClean P) S₁) C Z ∧
      Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem X A C Z κ) z (fuelR κ z))
        (fun κ z => TypedPush.exec (ucTypedPushSystem (fsmt P.msgDom).toProtocol
          (compSim (padSimClean P) S₁) C Z κ) z (fuelI κ z)) := by
  have wc := w.trans (pad_execCut_witness P h control w.eligible)
  exact ⟨wc.eligible, wc.carry C Z hZ, Game.Indistinguishable.trans
    (Computational.Close.of_eval_eq fun κ z =>
      eval_exec_ucTypedPushSystem X A C Z κ z (hZq κ z) (hAq κ) (hfuelR κ z))
    (Game.Indistinguishable.trans (wc.close C Z hZ) (Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_ucTypedPushSystem (fsmt P.msgDom).toProtocol (compSim (padSimClean P) S₁) C Z κ z
        (hZq κ z) ((hSq κ).comp (padSim_or_clean_ext P (.inr rfl) κ C)) (hfuelI κ z)).symm))⟩

/-! ### 5. Honest-run completeness -/

/-- Honest-run completeness in `ucTypedPushSystem` at sufficient fuel `ucPullBridgeFuel 6 1 ≤ fuel`
(`25 ≤ fuel`, not claimed minimal since three of the six queries are party queries). -/
theorem succProbability_padHybrid_honestDeliver_typedPush_eq_one (P : PadScheme) (κ : ℕ)
    (m : List Bool) (hm : P.msgDom κ m = true) (z : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel 6 1 ≤ fuel) :
    Game.succProbability (TypedPush.exec (ucTypedPushSystem (padHybridProtocol P)
      (dummyAdversary 2 PadRealQ PadRealR) ∅ (padHonestDeliverEnv m) κ) z fuel).eval = 1 := by
  have hZ : ProbOracleComp.IsQueryBounded (padHonestDeliverEnv m κ z) 6 :=
    (padHonestDeliverEnv_withinCalls m ∅ z κ).of_le fun q => by cases q <;> simp
  rw [eval_exec_ucTypedPushSystem (padHybridProtocol P) (dummyAdversary 2 PadRealQ PadRealR) ∅
    (padHonestDeliverEnv m) κ z hZ (Machine.isExtQueryBounded_id _) hfuel]
  exact succProbability_padHybrid_honestDeliver_eq_one P κ m hm z

/-! ### 6. Exact single-step fuel-timeout sharpness and truncation separations -/

/-- Deterministic probe issuing each query of `qs` on the adversary port, then deciding `true`. -/
@[expose] def padAdvSeqEnv (qs : List PadRealQ) :
    Environment 2 SmtInput (List Bool) PadRealQ PadRealR :=
  fun _ _ => qs.foldr (fun q rest => queryAdv q >>= fun _ => rest) (pure true)

private theorem padAdvSeqEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    ∀ qs : List PadRealQ, ProbOracleComp.IsQueryBounded (padAdvSeqEnv qs κ z) qs.length
  | [] => .pure true 0
  | _ :: qs => ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1)
      fun _ => padAdvSeqEnv_isQueryBounded κ z qs

private abbrev padSimOf (P : PadScheme) (clean : Bool) : PadSimAdv := fun κ C =>
  { State := PadSimState, init := pure (PadSimState.initial κ C)
    handle q s := ((padSimWith P P.ctGen κ C).handle q).run (if clean then s.clean P κ C else s) }

private theorem exists_padSimOf (P : PadScheme) {S : PadSimAdv}
    (hS : S = padSim P ∨ S = padSimClean P) : ∃ cl : Bool, S = padSimOf P cl :=
  hS.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)

private theorem fsmt_proto_net (dom : ℕ → List Bool → Bool) (S : PadSimAdv) (C : Finset (Fin 2))
    (Z : PadEnv) (κ : ℕ) (nq : RoutedNetQ 2 SmtInput SmtBackdoor) (f : SmtState) :
    ((ucTypedPushSystem (fsmt dom).toProtocol S C Z κ).comp .proto).handle ⟨.netQuery, nq⟩ f =
      pure (.emit .netReply (smtRouted dom C nq f).1, (smtRouted dom C nq f).2) :=
  (congrArg (fun p => Machine.closeProgram p >>= _) ((fsmt dom).corruptRouter_handle_inr_run_pure
    κ C (onIn := SmtState.input dom) (onBack := SmtState.backdoor)
    (fun _ _ _ => rfl) (fun _ _ => rfl) nq f)).trans rfl

section SharpnessHelpers

variable {NetQ NetR : Type} {π : Protocol 2 SmtInput (List Bool) NetQ NetR}
  {A : ExecAdversary 2 SmtInput (List Bool) NetQ NetR PadRealQ PadRealR}
  {C : Finset (Fin 2)} {Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR} {κ : ℕ}

private abbrev padSysSt (sE : PadEnvCont)
    (sA : UCAdvState 2 SmtInput (List Bool) NetQ NetR PadRealR (A κ C).State)
    (sP : (π κ C).State) : SystemState (ucTypedPushSystem π A C Z κ) :=
  ⟨sE, fun i => PushRole.casesOn i sA sP⟩

private abbrev PadAt (ts : PadSched NetQ NetR) (tok) :=
  ts.output = none ∧ ts.halted = ∅ ∧ ts.token = tok

private theorem runFrom_step_adv {m : ℕ} {ts : PadSched NetQ NetR} {inp} {sE : PadEnvCont}
    {sA sA'} {sP : (π κ C).State} {out} (hat : PadAt ts (.node .adv inp))
    (h : ((ucTypedPushSystem π A C Z κ).comp .adv).handle inp sA = pure (out, sA')) :
    runFrom (ucTypedPushSystem π A C Z κ) (m + 1) ts (padSysSt sE sA sP) =
      runFrom (ucTypedPushSystem π A C Z κ) m
        (ts.stepNode (ucTypedPushSystem π A C Z κ).wiring .adv out) (padSysSt sE sA' sP) := by
  obtain ⟨ho, hh, ht⟩ := hat
  rw [runFrom_succ_node_of_pure _ m ho ht (by simp [hh]) h]
  exact congrArg _ (congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun i => by cases i <;> rfl))

private theorem runFrom_step_hop {m : ℕ} {ts : PadSched NetQ NetR} {inp} {sE : PadEnvCont}
    {sA sA'} {sP sP' : (π κ C).State} {nq rr} (hat : PadAt ts (.node .adv inp))
    (hA : ((ucTypedPushSystem π A C Z κ).comp .adv).handle inp sA = pure (.emit .netQuery nq, sA'))
    (hP : ((ucTypedPushSystem π A C Z κ).comp .proto).handle ⟨.netQuery, nq⟩ sP =
      pure (.emit .netReply rr, sP')) :
    ∃ ts' : PadSched NetQ NetR, runFrom (ucTypedPushSystem π A C Z κ) (m + 2) ts
        (padSysSt sE sA sP) = runFrom (ucTypedPushSystem π A C Z κ) m ts' (padSysSt sE sA' sP') ∧
      PadAt ts' (.node .adv ⟨.netReply, rr⟩) := by
  obtain ⟨ho, hh, ht⟩ := hat
  let w := (ucTypedPushSystem π A C Z κ).wiring
  refine ⟨(ts.stepNode w .adv (.emit .netQuery nq)).stepNode w .proto (.emit .netReply rr),
    (runFrom_step_adv ⟨ho, hh, ht⟩ hA).trans ?_, ho, by simp [hh], rfl⟩
  exact (runFrom_succ_node_of_pure (ucTypedPushSystem π A C Z κ) m
    (ts := ts.stepNode w .adv (.emit .netQuery nq)) ho rfl (by simp [hh]) hP).trans
    (congrArg _ (congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
      (funext fun i => by cases i <;> rfl)))

private abbrev PadRound (m : ℕ) (q : PadRealQ) (sA sA' : (A κ C).State) (sP sP' : (π κ C).State)
    (r : PadRealR) : Prop :=
  ∀ (sE : PadEnvCont) (ts : PadSched NetQ NetR), PadAt ts (.node .adv ⟨.advQuery, q⟩) →
    ∃ ts' : PadSched NetQ NetR, runFrom (ucTypedPushSystem π A C Z κ) m ts
        (padSysSt sE (.idle sA) sP) = pure (ts', padSysSt sE (.idle sA') sP') ∧
      PadAt ts' (.env (.deliver ⟨.advReply, r⟩))

private theorem eval_run_exact_of_ready (z : List Bool) (k : ℕ)
    (hready : ∀ sA ∈ (A κ C).init.eval.support, ∀ sP ∈ (π κ C).init.eval.support,
      ∃ (ts' : PadSched NetQ NetR) (st' : SystemState (ucTypedPushSystem π A C Z κ)) (d : _),
        runFrom (ucTypedPushSystem π A C Z κ) k (SchedulerState.initial z)
            (padSysSt none (.idle sA) sP) = pure (ts', st') ∧ ts'.output = none ∧
          ts'.token = .env d ∧
          (ucTypedPushSystem π A C Z κ).env.handle d st'.env = pure (.decide true, none)) :
    (∀ f < k + 1, (run (ucTypedPushSystem π A C Z κ) z f).eval = PMF.pure none) ∧
      (∀ f ≥ k + 1, (run (ucTypedPushSystem π A C Z κ) z f).eval = PMF.pure (some true)) := by
  let S := ucTypedPushSystem π A C Z κ
  have hk : (run S z k).eval = PMF.pure none := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine PMF.bind_eq_pure_of_forall_mem_support fun _ h0 => ?_
    supp_cases h0 with ⟨sA, hsA, sP, hsP, rfl⟩
    obtain ⟨_, _, _, hr, ho, _, _⟩ := hready sA hsA sP hsP
    rw [hr, ProbComp.eval_pure, PMF.pure_map, ho]
  have hk1 : (run S z (k + 1)).eval = PMF.pure (some true) := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine PMF.bind_eq_pure_of_forall_mem_support fun _ h0 => ?_
    supp_cases h0 with ⟨sA, hsA, sP, hsP, rfl⟩
    obtain ⟨_, _, _, hr, ho, ht, hd⟩ := hready sA hsA sP hsP
    rw [runFrom_add, hr, pure_bind, runFrom_succ_env_of_pure S 0 ho ht hd, runFrom_zero,
      ProbComp.eval_pure, PMF.pure_map]
    rfl
  refine ⟨fun f hf => ?_, fun f hf =>
    (eval_run_eq_of_none_eq_zero S z (by simp [hk1]) hf).trans hk1⟩
  ext (_ | b)
  · have hle := eval_run_none_antitone S z (Nat.lt_succ_iff.mp hf)
    exact (le_antisymm (PMF.coe_le_one _ _) (by simpa [hk] using hle)).trans (by simp)
  · have hle := eval_run_some_mono S z (Nat.lt_succ_iff.mp hf) b
    exact (le_antisymm (by simpa [hk] using hle) bot_le).trans (by simp)

private theorem runFrom_advSeq_step (q : PadRealQ) (rest : List PadRealQ) {m : ℕ}
    {ts : PadSched NetQ NetR} {d} {sE : PadEnvCont} {sA sA' : (A κ C).State}
    {sP sP' : (π κ C).State} {r : PadRealR} (hat : PadAt ts (.env d))
    (hE : (ucTypedPushSystem π A C Z κ).env.handle d sE =
      ucEnvAction <$> advance (padAdvSeqEnv (q :: rest) 0 []))
    (hround : PadRound (π := π) (A := A) (C := C) (Z := Z) (κ := κ) m q sA sA' sP sP' r) :
    ∃ ts' : PadSched NetQ NetR, runFrom (ucTypedPushSystem π A C Z κ) (m + 1) ts
        (padSysSt sE (.idle sA) sP) =
        pure (ts', padSysSt (some ⟨.inr q, fun _ => padAdvSeqEnv rest 0 []⟩) (.idle sA') sP') ∧
      PadAt ts' (.env (.deliver ⟨.advReply, r⟩)) := by
  obtain ⟨ho, hh, ht⟩ := hat
  rw [runFrom_succ_env_of_pure (ucTypedPushSystem π A C Z κ) m ho ht hE]
  exact hround _ _ ⟨ho, by simp [hh], rfl⟩

private theorem runFrom_advSeq_list (m : ℕ) (inv : (A κ C).State → (π κ C).State → Prop) :
    ∀ (qs : List PadRealQ), (∀ q ∈ qs, ∀ sA sP, inv sA sP → ∃ sA' sP' r, inv sA' sP' ∧
        PadRound (π := π) (A := A) (C := C) (Z := Z) (κ := κ) m q sA sA' sP sP' r) →
      ∀ (ts : PadSched NetQ NetR) d sE sA sP, inv sA sP → PadAt ts (.env d) →
        (ucTypedPushSystem π A C Z κ).env.handle d sE =
          ucEnvAction <$> advance (padAdvSeqEnv qs 0 []) →
        ∃ (ts' : PadSched NetQ NetR) (st' : SystemState (ucTypedPushSystem π A C Z κ)) (d' : _),
          runFrom (ucTypedPushSystem π A C Z κ) ((m + 1) * qs.length) ts
              (padSysSt sE (.idle sA) sP) = pure (ts', st') ∧ ts'.output = none ∧
            ts'.token = .env d' ∧
            (ucTypedPushSystem π A C Z κ).env.handle d' st'.env = pure (.decide true, none)
  | [], _, ts, d, _, _, _, _, ⟨ho, _, ht⟩, hE => ⟨ts, _, d, runFrom_zero .., ho, ht, hE⟩
  | q :: rest, hstep, ts, _, _, sA, sP, hi, hat, hE => by
    obtain ⟨sA', sP', _, hi', hround⟩ := hstep q (.head _) sA sP hi
    obtain ⟨ts₂, hr₁, hat₂⟩ := runFrom_advSeq_step q rest hat hE hround
    obtain ⟨ts', st', d', hr₂, ho', ht', hd'⟩ := runFrom_advSeq_list m inv rest
      (fun q' hq' => hstep q' (.tail _ hq')) ts₂ _
      (some ⟨.inr q, fun _ => padAdvSeqEnv rest 0 []⟩) sA' sP' hi' hat₂ rfl
    exact ⟨ts', st', d', by
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm, runFrom_add, hr₁, pure_bind, hr₂],
      ho', ht', hd'⟩

end SharpnessHelpers

private theorem advantage_exec_of_none_true {e₁ e₂ : PortSig} {n₁ n₂ : PushRole → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} {z : List Bool} {f₁ f₂ : ℕ}
    (h₁ : (run S₁ z f₁).eval = PMF.pure none) (h₂ : (run S₂ z f₂).eval = PMF.pure (some true)) :
    Game.advantage (TypedPush.exec S₁ z f₁).eval (TypedPush.exec S₂ z f₂).eval = 1 := by
  rw [eval_exec, eval_exec, h₁, h₂, PMF.pure_map, PMF.pure_map]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

private theorem eval_run_padReal_advSeq (P : PadScheme) (C : Finset (Fin 2)) (κ : ℕ)
    (z : List Bool) (qs : List PadRealQ) :
    let SR := ucTypedPushSystem (padHybridProtocol P)
      (dummyAdversary 2 PadRealQ PadRealR) C (padAdvSeqEnv qs) κ
    (∀ f < ucPullBridgeFuel qs.length 1, (run SR z f).eval = PMF.pure none) ∧
      (∀ f ≥ ucPullBridgeFuel qs.length 1, (run SR z f).eval = PMF.pure (some true)) := by
  dsimp only
  rw [show ucPullBridgeFuel qs.length 1 = (3 + 1) * qs.length + 1 from
    congrArg (· + 1) (Nat.mul_right_comm 2 qs.length 2)]
  refine eval_run_exact_of_ready (π := padHybridProtocol P)
    (A := dummyAdversary 2 PadRealQ PadRealR) z ((3 + 1) * qs.length) fun ⟨⟩ _ sP _ =>
    runFrom_advSeq_list (π := padHybridProtocol P) (A := dummyAdversary 2 PadRealQ PadRealR)
      3 (fun _ _ => True) qs (fun q _ ⟨⟩ s _ => ?_)
      (SchedulerState.initial z) (.start z) none PUnit.unit sP trivial ⟨rfl, rfl, rfl⟩ rfl
  obtain ⟨r, s', hP⟩ : ∃ r s', ((padRealMachine P κ C).handle (.inr q)).run s = pure (r, s') := by
    rw [← show padRealPack P κ C (s.1, s.2 1, s.2 0) = s from
      Prod.ext rfl (funext fun j => by fin_cases j <;> rfl)]
    rcases q with ⟨i, x⟩ | ⟨⟩ | ⟨j, a⟩
    · exact ⟨_, _, padRealMachine_handle_inr_inl P κ C i x _ _⟩
    · exact ⟨_, _, padRealMachine_handle_outer P κ C _ _ _⟩
    · exact ⟨_, _, padRealMachine_handle_net P κ C j a _ _ _⟩
  refine ⟨PUnit.unit, s', r, trivial, fun sE ts₁ hat₁ => ?_⟩
  have hp : ((ucTypedPushSystem (padHybridProtocol P) (dummyAdversary 2 PadRealQ PadRealR) C
      (padAdvSeqEnv qs) κ).comp .proto).handle ⟨.netQuery, q⟩ s = pure (.emit .netReply r, s') :=
    (congrArg (fun p => Machine.closeProgram p >>= _) hP).trans rfl
  obtain ⟨ts₂, h12, ho₂, hh₂, ht₂⟩ := runFrom_step_hop (m := 1) (sE := sE)
    (sA := .idle PUnit.unit) (sA' := .waiting fun x => pure (x, PUnit.unit)) hat₁ rfl hp
  have h3 := (runFrom_step_adv (π := padHybridProtocol P) (A := dummyAdversary 2 PadRealQ PadRealR)
    (Z := padAdvSeqEnv qs) (m := 0) (sE := sE) (sA := .waiting fun x => pure (x, PUnit.unit))
    (sP := s') ⟨ho₂, hh₂, ht₂⟩ rfl).trans (runFrom_zero ..)
  exact ⟨_, h12.trans h3, ho₂, by simp [hh₂], rfl⟩

private theorem runFrom_fsmt_netAll (dom : ℕ → List Bool → Bool) (S : PadSimAdv)
    (C : Finset (Fin 2)) (Z : PadEnv) (κ : ℕ) (nqs : List (RoutedNetQ 2 SmtInput SmtBackdoor))
    (r : PadRealR) (sA' : (S κ C).State) (sE : PadEnvCont) :
    ∀ (ts : PadSched SmtBackdoor SmtStatus) inp sA (f : SmtState), PadAt ts (.node .adv inp) →
      ((ucTypedPushSystem (fsmt dom).toProtocol S C Z κ).comp .adv).handle inp sA =
        ucAdvAction <$> advance (queryNetAll nqs >>= fun _ => pure (r, sA')) →
      ∃ ts' : PadSched SmtBackdoor SmtStatus, runFrom (ucTypedPushSystem (fsmt dom).toProtocol
          S C Z κ) (2 * nqs.length + 1) ts (padSysSt sE sA f) = pure (ts', padSysSt sE (.idle sA')
            (nqs.foldl (fun s nq => (smtRouted dom C nq s).2) f)) ∧
        PadAt ts' (.env (.deliver ⟨.advReply, r⟩)) := by
  induction nqs with
  | nil =>
    rintro ts inp sA f ⟨ho, hh, ht⟩ hA
    exact ⟨_, (runFrom_step_adv ⟨ho, hh, ht⟩ hA).trans (runFrom_zero ..), ho, by simp [hh], rfl⟩
  | cons nq rest ih =>
    intro ts inp sA f hat hA
    have hA' : ((ucTypedPushSystem (fsmt dom).toProtocol S C Z κ).comp .adv).handle inp sA =
        pure (.emit .netQuery nq, .waiting fun _ => queryNetAll rest >>= fun _ => pure (r, sA')) :=
      hA.trans (by
        simp only [queryNetAll, List.foldlM_cons, bind_assoc, bind_map_left]
        rfl)
    obtain ⟨ts₂, h12, ha2⟩ := runFrom_step_hop (sE := sE) hat hA' (fsmt_proto_net dom S C Z κ nq f)
    obtain ⟨ts', hr, hat'⟩ := ih ts₂ _
      (.waiting fun _ => queryNetAll rest >>= fun _ => pure (r, sA')) _ ha2 rfl
    exact ⟨ts', h12.trans hr, hat'⟩

private theorem padRound_padSimOf_sub (P : PadScheme) (cl : Bool) (C : Finset (Fin 2)) (Z : PadEnv)
    (κ : ℕ) (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (s : PadSimState)
    (f : SmtState) {k : ℕ} (h0 : (0 : Fin 2) ∈ C) (hclean : s.clean P κ C = s)
    (hlen : (((s.observe C (SmtState.backdoor .status f).1).stepSubP P C j a).2.flush
      P κ C).length = k) : let y := (s.observe C (SmtState.backdoor .status f).1).stepSubP P C j a
    PadRound (π := (fsmt P.msgDom).toProtocol) (A := padSimOf P cl) (C := C) (Z := Z) (κ := κ)
      (2 * k + 3) (.inr (.sub j a)) s y.2 f
      ((y.2.flush P κ C).foldl (fun f' nq => (smtRouted P.msgDom C nq f').2) f)
      (.inr (.inr ⟨j, y.1⟩)) := by
  intro y sE ts hat
  have h1 : ((ucTypedPushSystem (fsmt P.msgDom).toProtocol (padSimOf P cl) C Z κ).comp
      .adv).handle ⟨.advQuery, .inr (.sub j a)⟩ (.idle s) =
      pure (.emit .netQuery (.inr .status), .waiting (padSimCont P P.ctGen κ C j a s)) := by
    change ucAdvAction <$> advance (((padSimWith P P.ctGen κ C).handle (.inr (.sub j a))).run
      (if cl then s.clean P κ C else s)) = _
    rw [hclean]
    cases cl <;> rfl
  obtain ⟨ts₂, h12, ha2⟩ := runFrom_step_hop (sE := sE) hat h1
    (fsmt_proto_net P.msgDom (padSimOf P cl) C Z κ (.inr .status) f)
  obtain ⟨ts', hr, hat'⟩ := runFrom_fsmt_netAll P.msgDom (padSimOf P cl) C Z κ _ _ _ sE ts₂ _
    (.waiting _) f ha2
    (congrArg (fun p => ucAdvAction <$> advance p)
      (padSimCont_noFetch P P.ctGen κ C j a s _ (by simp [PadSimState.needsCt, h0])))
  rw [← hlen]
  exact ⟨ts', h12.trans hr, hat'⟩

private theorem padRound_padSimOf_zero (P : PadScheme) (cl : Bool) (C : Finset (Fin 2)) (Z : PadEnv)
    (κ : ℕ) (j : Fin 2) (a) (s s' : PadSimState) (f : SmtState) (h0 : (0 : Fin 2) ∈ C)
    (hcl : s.clean P κ C = s)
    (hs' : ((s.observe C (SmtState.backdoor .status f).1).stepSubP P C j a).2 = s')
    (hfl : s'.flush P κ C = []) :
    PadRound (π := (fsmt P.msgDom).toProtocol) (A := padSimOf P cl) (C := C) (Z := Z) (κ := κ)
      3 (.inr (.sub j a)) s s' f f
      (.inr (.inr ⟨j, ((s.observe C (SmtState.backdoor .status f).1).stepSubP P C j a).1⟩)) := by
  have h := padRound_padSimOf_sub P cl C Z κ j a s f (k := 0) h0 hcl (by simp [hs', hfl])
  dsimp only at h
  rwa [hs', hfl] at h

/-- Exact single-step real-side fuel sharpness and real-lags-ideal separation: on `bZ` repeated
`.inr (.outer ())` queries, real decides `true` at exact threshold `ucPullBridgeFuel bZ 1`
(`4 * bZ + 1`) while ideal decides `true` at `ucPullBridgeFuel bZ 0` (`2 * bZ + 1`). -/
theorem pad_typedPush_real_fuel_sharpness (P : PadScheme)
    {S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR}
    (hS : S = padSim P ∨ S = padSimClean P) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) (bZ : ℕ) :
    let Z := padAdvSeqEnv (List.replicate bZ (.inr (.outer ())))
    let SR := ucTypedPushSystem (padHybridProtocol P) (dummyAdversary 2 PadRealQ PadRealR) C Z κ
    let SI := ucTypedPushSystem (fsmt P.msgDom).toProtocol S C Z κ
    ProbOracleComp.IsQueryBounded (Z κ z) bZ ∧
      (∀ f < ucPullBridgeFuel bZ 1, (run SR z f).eval = PMF.pure none) ∧
      (∀ f ≥ ucPullBridgeFuel bZ 1, (run SR z f).eval = PMF.pure (some true)) ∧
      (∀ f < ucPullBridgeFuel bZ 0, (run SI z f).eval = PMF.pure none) ∧
      (∀ f ≥ ucPullBridgeFuel bZ 0, (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → f < ucPullBridgeFuel bZ 1 →
        Game.advantage (TypedPush.exec SR z f).eval (TypedPush.exec SI z f).eval = 1) := by
  obtain ⟨cl, rfl⟩ := exists_padSimOf P hS
  let qs : List PadRealQ := List.replicate bZ (.inr (.outer ()))
  have hR := eval_run_padReal_advSeq P C κ z qs
  have hI := eval_run_exact_of_ready (π := (fsmt P.msgDom).toProtocol) (A := padSimOf P cl)
    (C := C) (Z := padAdvSeqEnv qs) (κ := κ) z ((1 + 1) * qs.length) fun sA _ f _ =>
    runFrom_advSeq_list (π := (fsmt P.msgDom).toProtocol) (A := padSimOf P cl) 1 (fun _ _ => True)
      qs (fun q hq s f _ => List.eq_of_mem_replicate hq ▸
        ⟨if cl then s.clean P κ C else s, f, .inr (.inl ()), trivial, fun sE ts hat =>
          runFrom_fsmt_netAll P.msgDom (padSimOf P cl) C _ κ [] _ _ sE ts _ _ f hat rfl⟩)
      (SchedulerState.initial z) (.start z) none sA f trivial ⟨rfl, rfl, rfl⟩ rfl
  simp only [qs, List.length_replicate] at hR hI
  rw [show (1 + 1) * bZ + 1 = ucPullBridgeFuel bZ 0 by simp [ucPullBridgeFuel]] at hI
  exact ⟨(padAdvSeqEnv_isQueryBounded κ z _).mono (by simp), hR.1, hR.2, hI.1, hI.2,
    fun f hlo hhi => advantage_exec_of_none_true (hR.1 f hhi) (hI.2 f hlo)⟩

/-- Exact single-step ideal-side sharpness of `ucPullBridgeFuel bZ (padSimExtBound C)` at
`C = {0, 1}` (`padSimExtBound {0, 1} = 1`): on `bZ` repeated `fke` `.status` queries, ideal times
out strictly below the threshold and decides `true` from the threshold on. -/
theorem pad_typedPush_ideal_corruptBoth_fuel_sharpness (P : PadScheme)
    {S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR}
    (hS : S = padSim P ∨ S = padSimClean P) (κ : ℕ) (z : List Bool) (bZ : ℕ) :
    let C : Finset (Fin 2) := {0, 1}
    let Z := padAdvSeqEnv (List.replicate bZ (.inr (.sub 0 (.inr .status))))
    let SR := ucTypedPushSystem (padHybridProtocol P) (dummyAdversary 2 PadRealQ PadRealR) C Z κ
    let SI := ucTypedPushSystem (fsmt P.msgDom).toProtocol S C Z κ
    ProbOracleComp.IsQueryBounded (Z κ z) bZ ∧
      (∀ f < ucPullBridgeFuel bZ (padSimExtBound C), (run SI z f).eval = PMF.pure none) ∧
      (∀ f ≥ ucPullBridgeFuel bZ (padSimExtBound C), (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ fR fI, ucPullBridgeFuel bZ 1 ≤ fR → fI < ucPullBridgeFuel bZ (padSimExtBound C) →
        Game.advantage (TypedPush.exec SR z fR).eval (TypedPush.exec SI z fI).eval = 1) := by
  obtain ⟨cl, rfl⟩ := exists_padSimOf P hS
  intro C Z SR SI
  rw [show padSimExtBound C = 1 by simp [C, padSimExtBound]]
  let qs : List PadRealQ := List.replicate bZ (.inr (.sub 0 (.inr .status)))
  have hR := eval_run_padReal_advSeq P C κ z qs
  have hI := eval_run_exact_of_ready (π := (fsmt P.msgDom).toProtocol) (A := padSimOf P cl)
    (C := C) (Z := Z) (κ := κ) z ((3 + 1) * qs.length) fun sA hsA f _ => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hsA
    exact runFrom_advSeq_list (π := (fsmt P.msgDom).toProtocol) (A := padSimOf P cl) 3
      (fun s _ => s = PadSimState.initial κ C) qs (fun q hq s f hs => by
        subst hs
        rw [List.eq_of_mem_replicate hq]
        exact ⟨_, f, _, rfl, padRound_padSimOf_zero P cl C Z κ 0 (.inr .status) _ _ f (by simp [C])
          (by simp [C, PadSimState.initial, PadSimState.clean])
          (by simp [C, PadSimState.initial, otp_channel_simps])
          (by simp [C, PadSimState.initial, otp_channel_simps])⟩)
      (SchedulerState.initial z) (.start z) none _ f rfl ⟨rfl, rfl, rfl⟩ rfl
  simp only [qs, List.length_replicate] at hR hI
  rw [show (3 + 1) * bZ + 1 = ucPullBridgeFuel bZ 1 from
    congrArg (· + 1) (Nat.mul_right_comm 2 bZ 2).symm] at hI
  exact ⟨(padAdvSeqEnv_isQueryBounded κ z _).mono (by simp), hI.1, hI.2, fun fR fI hlo hhi =>
    (Game.advantage_comm _ _).trans (advantage_exec_of_none_true (hI.1 fI hhi) (hR.2 fR hlo))⟩

/-- Corrupt-sender (`C = {0}`, `padSimExtBound {0} = 4`) reachable slope-`4` ideal-side fuel
sharpness and ideal-lags-real separation: after `setKey k`, `deliver 1`, `send c`, each of `r`
`fauth` `.release` queries forces `4` `fsmt` queries (`10` steps), deciding `true` at exact
threshold `10 * r + 13` and refuting `ucPullBridgeFuel (3 + r) 3 = 8 * r + 25` for all `r ≥ 7`. -/
theorem pad_typedPush_ideal_corruptSender_fuel_sharpness (P : PadScheme)
    {S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR}
    (hS : S = padSim P ∨ S = padSimClean P) (κ : ℕ) {k c : List Bool}
    (hk : P.keyDom κ k = true) (hc : P.ctDom κ c = true) (z : List Bool) (r : ℕ) :
    let C : Finset (Fin 2) := {0}
    let qs : List PadRealQ := [.inr (.sub 0 (.inr (.setKey k))), .inr (.sub 0 (.inr (.deliver 1))),
        .inr (.sub 1 (.inl (0, .send c)))] ++ List.replicate r (.inr (.sub 1 (.inr .release)))
    let Z := padAdvSeqEnv qs
    let SR := ucTypedPushSystem (padHybridProtocol P) (dummyAdversary 2 PadRealQ PadRealR) C Z κ
    let SI := ucTypedPushSystem (fsmt P.msgDom).toProtocol S C Z κ
    ProbOracleComp.IsQueryBounded (Z κ z) (3 + r) ∧
      (∀ f < 10 * r + 13, (run SI z f).eval = PMF.pure none) ∧
      (∀ f ≥ 10 * r + 13, (run SI z f).eval = PMF.pure (some true)) ∧
      (∀ f, ucPullBridgeFuel (3 + r) 1 ≤ f → f < 10 * r + 13 →
        Game.advantage (TypedPush.exec SR z f).eval (TypedPush.exec SI z f).eval = 1) := by
  obtain ⟨cl, rfl⟩ := exists_padSimOf P hS
  intro C qs Z SR SI
  have hlen : qs.length = 3 + r := by
    simp only [qs, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  have hR := eval_run_padReal_advSeq P C κ z qs
  rw [hlen] at hR
  let f0 : SmtState := { secParam := κ }
  let s1 : PadSimState := ⟨⟨κ, {}⟩, { secParam := κ, external := true, key := some k }⟩
  let s2 : PadSimState := ⟨⟨κ, {}⟩, { s1.ke with out1 := true }⟩
  let s3 : PadSimState := ⟨⟨κ, ⟨some c, false⟩⟩, s2.ke⟩
  let rel : List PadRealQ := List.replicate r (.inr (.sub 1 (.inr .release)))
  let q1 : PadRealQ := .inr (.sub 0 (.inr (.setKey k)))
  let q2 : PadRealQ := .inr (.sub 0 (.inr (.deliver 1)))
  let q3 : PadRealQ := .inr (.sub 1 (.inl (0, .send c)))
  have hI := eval_run_exact_of_ready (π := (fsmt P.msgDom).toProtocol) (A := padSimOf P cl)
    (C := C) (Z := Z) (κ := κ) z (10 * r + 12) fun sA hsA f hf => by
    supp_cases hsA [padSimOf]
    change f ∈ (PMF.pure f0).support at hf
    supp_cases hf
    obtain ⟨ts1, hr1, ha1⟩ := runFrom_advSeq_step (Z := Z) q1 (q2 :: q3 :: rel)
      (ts := SchedulerState.initial z) (d := .start z) (sE := none) ⟨rfl, rfl, rfl⟩ rfl
      (padRound_padSimOf_zero P cl C Z κ 0 (.inr (.setKey k)) (PadSimState.initial κ C) s1 f0
        (by simp [C]) (by simp [C, PadSimState.initial, PadSimState.clean])
        (by simp [C, s1, f0, PadSimState.initial, otp_channel_simps, hk])
        (by simp [C, s1, otp_channel_simps, PadSimState.due]))
    obtain ⟨ts2, hr2, ha2⟩ := runFrom_advSeq_step (Z := Z) q2 (q3 :: rel)
      (sE := some ⟨.inr q1, fun _ => padAdvSeqEnv (q2 :: q3 :: rel) 0 []⟩) ha1 rfl
      (padRound_padSimOf_zero P cl C Z κ 0 (.inr (.deliver 1)) s1 s2 f0 (by simp [C])
        (by simp [C, s1, PadSimState.clean, hk]) (by simp [C, s1, s2, f0, otp_channel_simps])
        (by simp [C, s1, s2, otp_channel_simps, PadSimState.due]))
    obtain ⟨ts3, hr3, ha3⟩ := runFrom_advSeq_step (Z := Z) q3 rel
      (sE := some ⟨.inr q2, fun _ => padAdvSeqEnv (q3 :: rel) 0 []⟩) ha2 rfl
      (padRound_padSimOf_zero P cl C Z κ 1 (.inl (0, .send c)) s2 s3 f0 (by simp [C])
        (by simp [C, s1, s2, PadSimState.clean, hk])
        (by simp [C, s1, s2, s3, f0, otp_channel_simps, hc])
        (by simp [C, s1, s2, s3, otp_channel_simps, PadSimState.due]))
    let inv (s : PadSimState) (_ : SmtState) : Prop :=
      ∃ ar r0 r1 o0, s = ⟨⟨κ, ⟨some c, ar⟩⟩, ⟨κ, true, some k, r0, r1, o0, true⟩⟩
    obtain ⟨ts', st', d', hr4, ho', ht', hd'⟩ := runFrom_advSeq_list
      (π := (fsmt P.msgDom).toProtocol) (A := padSimOf P cl) (C := C) (Z := Z) (κ := κ) 9 inv rel
      (fun q hq _ f ⟨ar, r0, r1, o0, hs⟩ => by
        subst hs
        rw [List.eq_of_mem_replicate hq]
        exact ⟨_, _, _, ⟨true, r0, f.receiverActive, o0, by simp [C, otp_channel_simps]⟩,
          padRound_padSimOf_sub P cl C Z κ 1 (.inr .release) _ f (k := 3) (by simp [C])
            (by simp [C, PadSimState.clean, hk, hc])
            (by simp [C, otp_channel_simps, PadSimState.due])⟩)
      ts3 _ (some ⟨.inr q3, fun _ => padAdvSeqEnv rel 0 []⟩) s3 f0
      ⟨false, false, false, false, rfl⟩ ha3 rfl
    rw [show rel.length = r from List.length_replicate] at hr4
    exact ⟨ts', st', d', by
      rw [show 10 * r + 12 = 4 + (4 + (4 + (9 + 1) * r)) by omega, runFrom_add, hr1, pure_bind,
        runFrom_add, hr2, pure_bind, runFrom_add, hr3, pure_bind, hr4], ho', ht', hd'⟩
  exact ⟨hlen ▸ padAdvSeqEnv_isQueryBounded κ z qs, hI.1, hI.2, fun f hlo hhi =>
    (Game.advantage_comm _ _).trans (advantage_exec_of_none_true (hI.1 f hhi) (hR.2 f hlo))⟩

/-! ### 7. Closed non-vacuous inline witnesses -/

/-- All-`κ` `PadScheme.xor` witness for `z ∈ (BitString.sampleList κ).eval.support`: completeness,
exact equality (`25` / `49`), tight `padSimExtBound ∅ = 3`, and modular composition. -/
private example (κ : ℕ) (z : List Bool) (hz : z ∈ (BitString.sampleList κ).eval.support) :
    let D := dummyAdversary 2 PadRealQ PadRealR
    let SR := ucTypedPushSystem (padHybridProtocol .xor) D ∅ (padHonestDeliverEnv z) κ
    let SI := ucTypedPushSystem (fsmt PadScheme.xor.msgDom).toProtocol (padSim .xor) ∅
      (padHonestDeliverEnv z) κ
    Game.succProbability (TypedPush.exec SR z 25).eval = 1 ∧
      (TypedPush.exec SR z 25).eval = (TypedPush.exec SI z 49).eval ∧
      ¬ (padSim .xor κ ∅).IsExtQueryBounded 2 ∧
      Game.advantage (ucTypedPushGame (composeHetFamily (padProtocol .xor) (padSubProtocols .xor))
          D (fun _ _ => 25) ⟨∅, padHonestDeliverEnv z, z⟩ κ)
        (ucTypedPushGame (fsmt PadScheme.xor.msgDom).toProtocol (compSim (compSim (padSim .xor)
          (hetMultiHybridSim fun _ => dummyAdversary 2 _ _)) D) (fun _ _ => 49)
          ⟨∅, padHonestDeliverEnv z, z⟩ κ) ≤ 0 := by
  intro D SR SI
  have hl := BitString.length_of_mem_support_uniformList (by rwa [BitString.eval_sampleList] at hz)
  have hZ (n : ℕ) (w : List Bool) : ProbOracleComp.IsQueryBounded (padHonestDeliverEnv z n w) 6 :=
    (padHonestDeliverEnv_withinCalls z ∅ w n).of_le fun q => by cases q <;> simp
  have hcomp := padCompose_typedPush_indistinguishableWithin .xor (π := padSubProtocols .xor)
    (S := fun _ => dummyAdversary 2 _ _) (ε := fun _ _ _ => 0)
    (fun _ _ _ _ _ => by simp [ucDummyGame]) D (Resource := Unit)
    (Within := fun _ _ t => t = ⟨∅, padHonestDeliverEnv z, z⟩) (bZ := fun _ _ => 6)
    (tA := fun _ _ => 1) (fuelR := fun _ _ => 25) (fuelI := fun _ _ => 49) (by
      rintro n _ _ rfl
      exact ⟨hZ n z, Machine.isExtQueryBounded_id _, 1, fun _ => Machine.isExtQueryBounded_id _,
        by decide, by simp [ucPullBridgeFuel, padSimExtBound]⟩)
  exact ⟨succProbability_padHybrid_honestDeliver_typedPush_eq_one .xor κ z
      (by simp [PadScheme.xor, hl]) z (by decide),
    eval_exec_pad_dummy_typedPush_eq .xor (.inl rfl) ∅ _ κ z (hZ κ z) (by decide) (by decide),
    by simp [padSim, padSimWith_isExtQueryBounded_iff, padSimExtBound],
    by simpa using hcomp κ () ⟨∅, padHonestDeliverEnv z, z⟩ rfl⟩

/-- `Profile.execCut` `PadScheme.xor` witness for every `C` with a `z`-reading `1`-query strict-PPT
environment: `IsPPT encBool` output laws and `Computational.Close` via `of_eval_eq`. -/
private example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 PadRealQ PadRealR
    let Z : PadEnv := fun _ z => queryAdv (.inr (.outer ())) >>= fun _ => pure (z.headD false)
    let rRun : Computational.Run := fun κ z =>
      TypedPush.exec (ucTypedPushSystem (padHybridProtocol .xor) D C Z κ) z 5
    let iRun : Computational.Run := fun κ z => TypedPush.exec (ucTypedPushSystem
      (fsmt PadScheme.xor.msgDom).toProtocol (compSim (padSimClean .xor) D) C Z κ) z 11
    IsPPT encBool rRun ∧ IsPPT encBool iRun ∧ Computational.Close rRun iRun := by
  intro D Z rRun iRun
  have hZp : Z.IsPPT smtParty padRealPort := by
    have hq := IsOraclePPTOn.query_take (Operation := Unit ⊕ Unit) (.inr ())
      (ComputableInPolyTime.const (padRealPort.query (.inr (.outer ()))) (encOut := encBits))
      (by fun_prop : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary)
    have hres : ComputableInPolyTime (fun p : EnvParam × List Bool => p.1.aux.headD false)
        (encProd encEnvParam encBits) encBool := by realize_ppt
    refine (hq.bind_with (second := fun e _ => pure (e.aux.headD false)) hres.isOraclePPTOn).congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
    simp only [Z, queryAdv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inr,
      Sum.elim_inr]
  have hZq (κ : ℕ) (z : List Bool) : ProbOracleComp.IsQueryBounded (Z κ z) 1 :=
    ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ => .pure _ 0
  have hfb : ucPullBridgeFuel 1 (1 * padSimExtBound C) ≤ 11 := by
    unfold ucPullBridgeFuel padSimExtBound
    split_ifs <;> omega
  obtain ⟨hR, hI⟩ := isPPT_exec_pad_typedPush_execCut .xor xorPad_efficient
    (by realize_ppt [PadScheme.xor]) padRealPort ⟨Adversary.isPPT_dummyAdversary 2 _, trivial⟩ C
    ⟨hZp, Computational.adversaryCap_dummy smtParty padRealPort C Z,
      protocolCap_padHybridProtocol_of_efficient .xor xorPad_efficient D C Z⟩
    (fuelR := fun _ _ => 5) (fuelI := fun _ _ => 11) hZq
    (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide) (fun _ _ => hfb)
  exact ⟨hR, hI, Computational.Close.of_eval_eq fun κ z => eval_exec_pad_typedPush_eq .xor
    (.inr rfl) D C Z κ z (hZq κ z) (Machine.isExtQueryBounded_id _) (by decide) hfb⟩

/-- All-`κ` `PadScheme.xor` witness: `C = {0}` slope-`4` separation at `r = 7`
(`fuel = 81 = ucPullBridgeFuel 10 3 < 83`) sampled by `BitString.sampleList`. -/
private example (κ : ℕ) :
    let D := dummyAdversary 2 PadRealQ PadRealR
    let qs : List PadRealQ := [.inr (.sub 0 (.inr (.setKey (List.replicate κ false)))),
      .inr (.sub 0 (.inr (.deliver 1))), .inr (.sub 1 (.inl (0, .send (List.replicate κ true))))] ++
      List.replicate 7 (.inr (.sub 1 (.inr .release)))
    let Z := padAdvSeqEnv qs
    Game.advantage (Computational.sampled (fun n z => TypedPush.exec (ucTypedPushSystem
          (padHybridProtocol .xor) D {0} Z n) z 81) BitString.sampleList κ)
        (Computational.sampled (fun n z => TypedPush.exec (ucTypedPushSystem
          (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor) {0} Z n) z 81)
          BitString.sampleList κ) = 1 := by
  intro D qs Z
  rw [Computational.sampled, Computational.sampled,
    PMF.bind_eq_pure_of_forall_mem_support (b := true) fun z _ => by
      simpa only [eval_exec, PMF.pure_map, Option.getD_some] using congrArg (PMF.map (·.getD false))
        ((eval_run_padReal_advSeq .xor {0} κ z qs).2 81 (by simp [qs, ucPullBridgeFuel])),
    PMF.bind_eq_pure_of_forall_mem_support (b := false) fun z _ => by
      obtain ⟨_, hlo, _, _⟩ := pad_typedPush_ideal_corruptSender_fuel_sharpness .xor (.inr rfl) κ
        (k := List.replicate κ false) (c := List.replicate κ true)
        (by simp [PadScheme.xor]) (by simp [PadScheme.xor]) z 7
      simpa only [eval_exec, PMF.pure_map, Option.getD_none] using
        congrArg (PMF.map (·.getD false)) (hlo 81 (by omega))]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

end Cslib.Crypto.Protocols.UC
