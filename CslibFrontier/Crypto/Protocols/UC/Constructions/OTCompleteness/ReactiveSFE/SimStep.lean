/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Coupling
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.CouplingBackdoor
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Single-Activation Machine Steps for Multi-Round Reactive SFE Simulation

Original library proof infrastructure (no cited external theorem; part of `#1212` and `#5285`)
lifting the pure state-level coupling lemmas of `ReactiveSFE.Coupling` to deterministic
single-activation transitions of `reactiveSFEAuthMachine` (`reactiveSFEHybrid` composed with
`fAuthGMW` behind `corruptRouter`) and `reactiveSFEIdealMachine` (`execMachine` of `fReactiveSFE`
with `reactiveSFESim`), consumed by `ReactiveSFE.Simulation`.

All results hold for every `n : ℕ` (including `n = 0`) and arbitrary (possibly non-uniform)
transition-circuit families in the static-corruption, single-session, pull-based UC model (not ITM
UC [Canetti2020]).

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveSFEAuthMachine`: real execution machine over `fAuthGMW`
  (mirroring `gmwCircuitFamilyAuthMachine`).
* `Cslib.Crypto.Protocols.UC.reactiveSFEIdealMachine`: ideal execution machine pairing
  `fReactiveSFE` with `reactiveSFESim`.

## Main results

* `Cslib.Crypto.Protocols.UC.reactiveSFEAuthMachine_handle_inr_inl`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEAuthMachine_handle_inr_unit`: outer corrupted-party and
  trivial-unit network activations of `reactiveSFEAuthMachine`.
* `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.step_honest`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.step_corruptAuth`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.step_backdoor`: matched partial-corruption single-step
  transitions preserving `ReactiveSFEInv`.
* `Cslib.Crypto.Protocols.UC.reactiveSFE_step_univ`: matched full-corruption (`Cset = Finset.univ`)
  single-step transition.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability

/-! ### Real and ideal execution machines -/

/-- Routed real execution machine of `reactiveSFEHybrid` composed with `fAuthGMW` (mirroring
`gmwCircuitFamilyAuthMachine`). -/
abbrev reactiveSFEAuthMachine (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) :=
  corruptRouter Cset (compose (reactiveSFEHybrid n cfg C)
    (fAuthGMW n (reactiveSFECap n cfg C)).toProtocol κ Cset)

/-- Ideal execution machine pairing `fReactiveSFE` with `reactiveSFESim`. -/
abbrev reactiveSFEIdealMachine (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool)
    (κ : ℕ) (Cset : Finset (Fin n)) :=
  execMachine (fReactiveSFE n cfg F).toProtocol (reactiveSFESim n cfg C) κ Cset

private abbrev rSfeM (n : ℕ) (cfg : ReactiveSFEParams) (F : ℕ × List Bool → List Bool)
    (κ : ℕ) (Cset : Finset (Fin n)) :=
  corruptRouter Cset ((fReactiveSFE n cfg F).toProtocol κ Cset)

/-! ### Shared routing and `runFrom` helpers -/

private theorem rSfeM_inr_inl_mem {n : ℕ} (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (κ : ℕ) (Cset : Finset (Fin n))
    {c : Fin n} (hc : c ∈ Cset) (x : ReactiveSFEInput) (sfe : ReactiveSFEState n) :
    ((rSfeM n cfg F κ Cset).handle (.inr (.inl (c, x)))).run sfe =
      pure (.inl (sfe.onInput cfg F c x).1, (sfe.onInput cfg F c x).2) := by
  dsimp only [rSfeM]
  rw [corruptRouter_handle_inr_inl_of_mem _ _ hc]
  rfl

private theorem rSfeM_inr_inr {n : ℕ} (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFEBackdoor n) (sfe : ReactiveSFEState n) :
    ((rSfeM n cfg F κ Cset).handle (.inr (.inr q))).run sfe =
      pure (.inr (sfe.onBackdoor cfg q).1, (sfe.onBackdoor cfg q).2) := by
  dsimp only [rSfeM]
  rw [corruptRouter_handle_inr_inr]
  rfl

private theorem rIdealM_inr_of_run {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool)
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : ReactiveSFERealQ n)
    (sS sS' : DenseAuthState n) (sfe sfe' : ReactiveSFEState n) (rep : ReactiveSFERealR n)
    (h : (rSfeM n cfg F κ Cset).runFrom
      (liftNet ((reactiveSFESimHandle n cfg C κ Cset nq).run sS)) sfe =
      pure ((rep, sS'), sfe')) :
    ((reactiveSFEIdealMachine n cfg C F κ Cset).handle (.inr nq)).run (sS, sfe) =
      pure (rep, (sS', sfe')) := by
  change (fun ((r, a), b) => (r, (a, b))) <$>
    (rSfeM n cfg F κ Cset).runFrom
      (liftNet ((reactiveSFESimHandle n cfg C κ Cset nq).run sS)) sfe = _
  rw [h]
  rfl

private theorem rIdealM_inr_pure {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool)
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : ReactiveSFERealQ n)
    (sS sS' : DenseAuthState n) (sfe : ReactiveSFEState n) (rep : ReactiveSFERealR n)
    (h : (reactiveSFESimHandle n cfg C κ Cset nq).run sS = pure (rep, sS')) :
    ((reactiveSFEIdealMachine n cfg C F κ Cset).handle (.inr nq)).run (sS, sfe) =
      pure (rep, (sS', sfe)) :=
  rIdealM_inr_of_run cfg C F κ Cset nq sS sS' sfe sfe rep (by
    rw [h]
    dsimp only [liftNet]
    uc_norm)

private theorem rRealM_inr_sub {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (sq : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (st : List (ℕ × Fin n)) (a : AuthGMWState n)
    {sr : RoutedNetR AuthGMWOutput (AuthGMWBackR n)} {a' : AuthGMWState n}
    (h : ((corruptRouter Cset ((fAuthGMW n (reactiveSFECap n cfg C)).toProtocol κ Cset)).handle
      (.inr sq)).run a = pure (sr, a')) :
    ((reactiveSFEAuthMachine n cfg C κ Cset).handle (.inr (.inr (.inr sq)))).run (st, a) =
      pure (.inr (.inr sr), (st, a')) := by
  dsimp only [reactiveSFEAuthMachine]
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  dsimp only [compose, Machine.comp, hybridWrap, hybridWrapWith, StateT.run, StateT.lift]
  uc_norm [h]

private theorem auth_inr_inl_mem {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : AuthGMWInput n) (a : AuthGMWState n) :
    ((corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).handle (.inr (.inl (i, x)))).run a =
      pure (.inl (a.onInput i x).1, (a.onInput i x).2) := by
  rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
  rfl

private theorem auth_inr_inr {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    (bq : AuthGMWBackQ n) (a : AuthGMWState n) :
    ((corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).handle (.inr (.inr bq))).run a =
      pure (.inr (a.onBackdoor bq).1, (a.onBackdoor bq).2) := by
  rw [corruptRouter_handle_inr_inr]
  rfl

private theorem sm_opened_eq {n M : ℕ} {Cset : Finset (Fin n)} {a : AuthGMWState n}
    {s : DenseAuthState n} (hv : s.Valid M)
    (hsm : ReactiveSFESimMatch Cset a (s.toBoundedAuthState M).toAuthState) (w : ℕ) (p : Fin n) :
    s.opened.getD w (fun _ => false) p = a.opened w p := by
  have h := congrFun (congrFun hsm.opened_eq w) p
  rw [DenseAuthState.toAuthState_toBoundedAuthState_of_valid hv] at h
  exact h.symm

private theorem runFrom_auth_mapM_const {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {Cset : Finset (Fin n)}
    {i : Fin n} {α : Type} (f : α → AuthGMWInput n) (g : α → Option AuthGMWOutput)
    (a : AuthGMWState n)
    (hg : ∀ y, ((corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).handle
      (.inl (i, f y))).run a = pure (g y, a)) (xs : List α) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
        (liftParty (xs.mapM fun y =>
          ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, f y))) a =
      pure (xs.map g, a) := by
  induction xs with
  | nil => rfl
  | cons y _ ih =>
    simp only [List.mapM_cons, List.map_cons]
    uc_norm [hg y, ih]

/-! ### Outer network activations of `reactiveSFEAuthMachine` -/

/-- Any outer corrupted-party activation `.inr (.inl (i, x))` on `reactiveSFEAuthMachine` returns
`.inl none`, leaves `fAuthGMW`'s state unchanged, and preserves honest entries of `st`. -/
theorem reactiveSFEAuthMachine_handle_inr_inl {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (i : Fin n) (x : ReactiveSFEInput) (st : List (ℕ × Fin n)) (a : AuthGMWState n) :
    ∃ st', (∀ r, ∀ h ∉ Cset, st'.contains (r, h) = st.contains (r, h)) ∧
      ((reactiveSFEAuthMachine n cfg C κ Cset).handle (.inr (.inl (i, x)))).run (st, a) =
        pure (.inl none, (st', a)) := by
  by_cases hi : i ∈ Cset
  · have hmap {α : Type} (f : α → AuthGMWInput n) (xs : List α) :=
      runFrom_auth_mapM_const (cap := reactiveSFECap n cfg C) (κ := κ) (Cset := Cset)
        (i := i) f (fun _ => none) a (fun y => by
          rw [corruptRouter_handle_inl_of_mem _ _ hi (f y)]
          rfl) xs
    have hrun : ((reactiveSFEAuthMachine n cfg C κ Cset).handle (.inr (.inl (i, x)))).run (st, a) =
        (fun ((r, st'), a') => ((.inl r : ReactiveSFERealR n), (st', a'))) <$>
          (corruptRouter Cset ((fAuthGMW n (reactiveSFECap n cfg C)).toProtocol κ Cset)).runFrom
            (liftParty ((reactiveSFEHybridHandle n cfg C κ (.inl (i, x))).run st)) a := by
      dsimp only [reactiveSFEAuthMachine]
      rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
      refine (StateT.run_map _ _ _).trans ?_
      dsimp only [compose, Machine.comp, hybridWrap, hybridWrapWith, reactiveSFEHybrid, StateT.run]
      uc_norm
    cases x with
    | input r val =>
      by_cases hc : (decide (r < cfg.maxRounds κ) && decide (val.length = cfg.wIn κ) &&
          !st.contains (r, i)) = true
      · refine ⟨(r, i) :: st, fun r' h hh => ?_, ?_⟩
        · have hne : (r', h) ≠ (r, i) := fun he => hh ((Prod.mk.inj he).2 ▸ hi)
          simp [hne]
        · rw [hrun]
          dsimp only [reactiveSFEHybridHandle, StateT.run]
          rw [ite_eq_left hc]
          uc_norm [hmap (fun cmd => cmd)]
      · refine ⟨st, fun _ _ _ => rfl, ?_⟩
        rw [hrun]
        dsimp only [reactiveSFEHybridHandle, StateT.run]
        rw [ite_eq_right hc]
        uc_norm
    | query r =>
      refine ⟨st, fun _ _ _ => rfl, ?_⟩
      rw [hrun]
      dsimp only [reactiveSFEHybridHandle, StateT.run]
      split_ifs
      · uc_norm [hmap AuthGMWInput.queryOpen]
        have hdec : ∀ (ws : List ℕ), gmwDecodeOpenReplies (ws.map fun _ => none) = none :=
          fun ws => by cases ws <;> simp [gmwDecodeOpenReplies]
        rw [hdec]
        rfl
      · uc_norm
  · refine ⟨st, fun _ _ _ => rfl, ?_⟩
    dsimp only [reactiveSFEAuthMachine]
    rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    rfl

/-- The trivial outer `Unit` network activation of `reactiveSFEAuthMachine` is a no-op. -/
theorem reactiveSFEAuthMachine_handle_inr_unit {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (st : List (ℕ × Fin n)) (a : AuthGMWState n) :
    ((reactiveSFEAuthMachine n cfg C κ Cset).handle (.inr (.inr (.inl ())))).run (st, a) =
      pure (.inr (.inl ()), (st, a)) := by
  dsimp only [reactiveSFEAuthMachine]
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  dsimp only [compose, Machine.comp, hybridWrap, hybridWrapWith, reactiveSFEHybrid,
    reactiveSFEHybridHandle, StateT.run]
  uc_norm

/-! ### Ideal-side execution of `reactiveSFEFlushCorrupt` and `reactiveSFECorruptOpenReply` -/

/-- Running `reactiveSFEFlushCorrupt` against routed `fReactiveSFE` on an in-range round `r` and a
valid state records each unsubmitted corrupted party's `reactiveSFEExtractInput` without changing
`delivered`, `aborted`, or any other input slot. -/
private theorem runFrom_reactiveSFEFlushCorrupt {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool)
    {κ : ℕ} (Cset : Finset (Fin n)) (s₁ : DenseAuthState n) {r : ℕ} (hr : r < cfg.maxRounds κ)
    {sfe : ReactiveSFEState n} (hv : sfe.Valid cfg κ Cset) :
    ∃ sfe' : ReactiveSFEState n,
      (rSfeM n cfg F κ Cset).runFrom (liftNet
        (reactiveSFEFlushCorrupt (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset s₁ r)) sfe =
        pure ((), sfe') ∧
      sfe'.Valid cfg κ Cset ∧ sfe'.delivered = sfe.delivered ∧ sfe'.aborted = sfe.aborted ∧
      ∀ r' j, sfe'.inputs.lookup (r', j) =
        if r' = r ∧ j ∈ Cset ∧ sfe.inputs.lookup (r, j) = none then
          some (reactiveSFEExtractInput (cfg.wState κ) (cfg.wIn κ) (C κ).code s₁ r j)
        else sfe.inputs.lookup (r', j) := by
  let ext (c : Fin n) := reactiveSFEExtractInput (cfg.wState κ) (cfg.wIn κ) (C κ).code s₁ r c
  let body (_ : Unit) (c : Fin n) :
      ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) Unit :=
    if c ∈ Cset then queryNet (.inl (c, .input r (ext c))) >>= fun _ => pure () else pure ()
  suffices hgen : ∀ (L : List (Fin n)) (t : ReactiveSFEState n), t.Valid cfg κ Cset →
      ∃ t', (rSfeM n cfg F κ Cset).runFrom (liftNet (L.foldlM body ())) t = pure ((), t') ∧
        t'.Valid cfg κ Cset ∧ t'.delivered = t.delivered ∧ t'.aborted = t.aborted ∧
        ∀ r' j, t'.inputs.lookup (r', j) =
          if r' = r ∧ j ∈ L ∧ j ∈ Cset ∧ t.inputs.lookup (r, j) = none then some (ext j)
          else t.inputs.lookup (r', j) by
    obtain ⟨sfe', hrun, hvt, hdel, hab, hlk⟩ := hgen (List.finRange n) sfe hv
    exact ⟨sfe', hrun, hvt, hdel, hab, fun r' j => (hlk r' j).trans (if_congr (by simp) rfl rfl)⟩
  intro L
  induction L with
  | nil => exact fun t ht => ⟨t, rfl, ht, rfl, rfl, fun _ _ => by simp⟩
  | cons c rest ih =>
    intro t ht
    rw [List.foldlM_cons]
    by_cases hc : c ∈ Cset
    · let t₁ := (t.onInput cfg F c (.input r (ext c))).2
      have hlen : (ext c).length = cfg.wIn κ := by simp [ext, reactiveSFEExtractInput]
      obtain ⟨t', hrun, hvt, hdel, hab, hlk⟩ := ih t₁ (ht.onInput F c _)
      have ht₁ : t₁.delivered = t.delivered ∧ t₁.aborted = t.aborted ∧
          ∀ r' j, t₁.inputs.lookup (r', j) =
            if r' = r ∧ j = c ∧ t.inputs.lookup (r, c) = none then some (ext c)
            else t.inputs.lookup (r', j) := by
        simp only [t₁, ReactiveSFEState.onInput, ht.secParam_eq, decide_eq_true hr,
          decide_eq_true hlen, Bool.true_and]
        cases t.inputs.lookup (r, c) <;> simp [List.lookup_cons_eq_ite, Prod.mk.injEq]
      refine ⟨t', ?_, hvt, hdel.trans ht₁.1, hab.trans ht₁.2.1, fun r' j => ?_⟩
      · simp only [body, ite_eq_left hc, queryNet, liftNet] at hrun ⊢
        uc_norm [rSfeM_inr_inl_mem cfg F κ Cset hc (.input r (ext c)) t]
        exact hrun
      · rw [hlk, ht₁.2.2, ht₁.2.2]
        by_cases h1 : r' = r <;> by_cases h2 : j = c <;> simp only [h1, h2, hc, true_and,
          false_and, and_false, ↓reduceIte, List.mem_cons, true_or, false_or]
        cases t.inputs.lookup (r, c) <;> simp
    · obtain ⟨t', hrun, hvt, hdel, hab, hlk⟩ := ih t ht
      refine ⟨t', by simpa only [body, ite_eq_right hc, pure_bind] using hrun,
        hvt, hdel, hab, fun r' j => (hlk r' j).trans ?_⟩
      exact if_congr (by by_cases h2 : j = c <;> simp [h2, hc]) rfl rfl

namespace ReactiveSFEInv

section Partial

variable {n : ℕ} {cfg : ReactiveSFEParams} {C : ReactiveSFECircuitFamily n cfg}
  {F : ℕ × List Bool → List Bool} {κ : ℕ} {Cset : Finset (Fin n)}

/-- Under `ReactiveSFEInv`, running `reactiveSFECorruptOpenReply` for `c ∈ Cset` against routed
`fReactiveSFE` produces `(aR.onInput c (.queryOpen w)).1` and leaves `sfe` unchanged. -/
private theorem run_corruptOpenReply {st aR sS sfe}
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {c : Fin n} (hc : c ∈ Cset) (w : ℕ) :
    (rSfeM n cfg F κ Cset).runFrom (liftNet
      (reactiveSFECorruptOpenReply (reactiveSFECap n cfg C κ) (cfg.wState κ) (cfg.wIn κ)
        (C κ).code sS c w)) sfe =
      pure ((aR.onInput c (.queryOpen w)).1, sfe) := by
  have hab_eq : sS.aborted = aR.aborted := by
    simpa [DenseAuthState.toAuthState_toBoundedAuthState_of_valid hI.sS_valid] using
      hI.sm.aborted_eq.symm
  dsimp only [reactiveSFECorruptOpenReply, AuthGMWState.onInput]
  rw [sm_opened_eq hI.sS_valid hI.sm w c, hab_eq, hI.cap_eq]
  by_cases hcond : w < reactiveSFECap n cfg C κ ∧ aR.opened w c = true
  · obtain ⟨hwM, hop⟩ := hcond
    obtain ⟨_, hdef, hmem⟩ := hI.opened_spec w c hop
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
    let mIn := cfg.wState κ + n * cfg.wIn κ
    let stride := reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let r := w / stride
    have hr : r < cfg.maxRounds κ :=
      (Nat.div_lt_iff_lt_mul (reactiveSFECodeStride_pos _ _ _ _)).mpr hwM
    have hdel := hI.del_corrupt w c hc hop
    have hpre := hI.del_prefix _ c hdel
    obtain ⟨hzb, hout⟩ := hI.round_wire_vals hC hr hpre
    have hmod_of {loc : ℕ} (hweq : w = w / stride * stride + loc) :
        w % gmwCodeCap 1 mIn (C κ).code = loc := by
      have hdm := Nat.div_add_mod w stride
      rw [Nat.mul_comm] at hdm
      change w % stride = loc
      omega
    simp only [hwM, hop, decide_true, Bool.true_and, and_self, ↓reduceIte, hb, Option.map_some]
    rcases mem_reactiveSFERoundOpenWires_iff.mp hmem with hweq | ⟨j, hj, hweq⟩
    · rw [ite_eq_left (hmod_of hweq), hzb b (hweq ▸ hb)]
      rfl
    · have hmod := hmod_of hweq
      have hnezb : w % gmwCodeCap 1 mIn (C κ).code ≠ gmwZeroBarrier 1 mIn := by
        simp only [hmod, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier, Nat.one_mul]
        omega
      have hdiv : ((C κ).code.2.length - cfg.wState κ) / n = cfg.wOut κ := by
        simp [Circuit.code, Nat.mul_div_right _ c.pos]
      rw [ite_eq_right hnezb, ite_eq_left (hmod.symm ▸ Nat.le_add_right _ _),
        show w / gmwCodeCap 1 (cfg.wState κ + n * cfg.wIn κ) (C κ).code = r from rfl]
      dsimp only [queryNet, liftNet]
      uc_norm [rSfeM_inr_inl_mem cfg F κ Cset hc (.query r) sfe]
      have hq : sfe.onInput cfg F c (.query r) =
          (some (.output (reactiveSFEEvalAt (cfg.wState κ) (cfg.wOut κ) (fun u => F (κ, u))
            sfe.roundInputs r c)), sfe) := by
        simp only [ReactiveSFEState.onInput, hI.sfe_valid.secParam_eq, decide_eq_true hr,
          hdel, hpre, ↓reduceIte, r, stride]
      rw [hq]
      dsimp only
      rw [hmod, Nat.add_sub_cancel_left, hdiv, (div_mod_stride hj).2, hout c hj b (hweq ▸ hb)]
      rfl
  · have hf : (decide (w < reactiveSFECap n cfg C κ) && aR.opened w c) = false :=
      Bool.eq_false_iff.mpr fun h => hcond (by simpa using h)
    simp only [hf, Bool.false_eq_true, hcond, ↓reduceIte]
    cases aR.aborted <;> rfl

private theorem runFrom_auth_fold {cap : ℕ → ℕ} {i : Fin n} (hi : i ∉ Cset)
    (xs : List (AuthGMWInput n)) (a : AuthGMWState n) :
    ∃ rs, (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
        (liftParty (xs.mapM fun cmd =>
          ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, cmd))) a =
      pure (rs, xs.foldl (fun s cmd => (s.onInput i cmd).2) a) := by
  induction xs generalizing a with
  | nil => exact ⟨[], rfl⟩
  | cons x _ ih =>
    have h1 : ((corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).handle
        (.inl (i, x))).run a = pure (a.onInput i x) := by
      rw [corruptRouter_handle_inl_of_notMem _ _ hi x]
      rfl
    obtain ⟨rs, hrs⟩ := ih (a.onInput i x).2
    refine ⟨(a.onInput i x).1 :: rs, ?_⟩
    simp only [List.mapM_cons, List.foldl_cons]
    uc_norm [h1, hrs]

/-- Matched single-step transition for an outer party-port query `.inl (i, x)` preserving
`ReactiveSFEInv`. -/
theorem step_honest {st aR sS sfe} (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (i : Fin n) (x : ReactiveSFEInput) :
    ∃ rep st' aR' sfe',
      ((reactiveSFEAuthMachine n cfg C κ Cset).handle (.inl (i, x))).run (st, aR) =
        pure (rep, (st', aR')) ∧
      ((reactiveSFEIdealMachine n cfg C F κ Cset).handle (.inl (i, x))).run (sS, sfe) =
        pure (rep, (sS, sfe')) ∧
      ReactiveSFEInv cfg C κ Cset st' aR' sS sfe' := by
  by_cases hi : i ∈ Cset
  · exact ⟨none, st, aR, sfe,
      congrArg (StateT.run · _) (corruptRouter_handle_inl_of_mem _ _ hi x),
      congrArg (StateT.run · _) (execMachine_handle_inl_of_mem _ _ _ _ hi x), hI⟩
  · have hId (p) (hp : sfe.onInput cfg F i x = p) :
        ((reactiveSFEIdealMachine n cfg C F κ Cset).handle (.inl (i, x))).run (sS, sfe) =
          pure (p.1, (sS, p.2)) :=
      hp ▸ (execMachine_handle_inl_of_notMem (fReactiveSFE n cfg F).toProtocol
        (reactiveSFESim n cfg C) κ Cset hi x (sS, sfe)).trans rfl
    have hRl : ((reactiveSFEAuthMachine n cfg C κ Cset).handle (.inl (i, x))).run (st, aR) =
        (fun ((r, st'), a') => (r, (st', a'))) <$>
          (corruptRouter Cset ((fAuthGMW n (reactiveSFECap n cfg C)).toProtocol κ Cset)).runFrom
            (liftParty ((reactiveSFEHybridHandle n cfg C κ (.inl (i, x))).run st)) aR := by
      dsimp only [reactiveSFEAuthMachine]
      rw [corruptRouter_handle_inl_of_notMem _ _ hi x]
      rfl
    cases x with
    | input r val =>
      have hce : (decide (r < cfg.maxRounds sfe.secParam) &&
          decide (val.length = cfg.wIn sfe.secParam) && (sfe.inputs.lookup (r, i)).isNone) =
          (decide (r < cfg.maxRounds κ) && decide (val.length = cfg.wIn κ) &&
            !st.contains (r, i)) := by
        rw [hI.sfe_valid.secParam_eq]
        by_cases hr : r < cfg.maxRounds κ
        · rw [hI.honest_sub r hr i hi]
          cases sfe.inputs.lookup (r, i) <;> simp [hr]
        · simp [hr]
      by_cases hc : (decide (r < cfg.maxRounds κ) && decide (val.length = cfg.wIn κ) &&
          !st.contains (r, i)) = true
      · obtain ⟨⟨hr, hlen⟩, hnew⟩ := (by
          simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hc :
            (r < cfg.maxRounds κ ∧ val.length = cfg.wIn κ) ∧ st.contains (r, i) = false)
        obtain ⟨_, hrs⟩ := runFrom_auth_fold (κ := κ) (cap := reactiveSFECap n cfg C) hi
          (reactiveSFERoundPartyCmds n (cfg.wState κ) (cfg.wIn κ) (C κ).code r i val) aR
        refine ⟨none, _, _, _, hRl.trans ?_, hId (none, _)
          (by simp only [ReactiveSFEState.onInput, hce, hc, ↓reduceIte]),
          hI.onHonestInput hi hr hlen hnew⟩
        simp only [reactiveSFEHybridHandle, StateT.run, hc, ↓reduceIte]
        uc_norm [hrs]
      · refine ⟨none, st, aR, sfe, hRl.trans ?_, hId (none, sfe)
          (by simp only [ReactiveSFEState.onInput, hce, hc, Bool.false_eq_true, ↓reduceIte]), hI⟩
        simp only [reactiveSFEHybridHandle, StateT.run, hc, Bool.false_eq_true, ↓reduceIte]
        uc_norm
    | query r =>
      have hsnd : (sfe.onInput cfg F i (.query r)).2 = sfe := by
        dsimp only [ReactiveSFEState.onInput]
        split_ifs <;> rfl
      refine ⟨_, st, aR, sfe, hRl.trans ?_, hId (_, sfe) (Prod.ext rfl hsnd), hI⟩
      by_cases hr : r < cfg.maxRounds κ
      · have hqo := runFrom_auth_mapM_const (cap := reactiveSFECap n cfg C) (κ := κ) (Cset := Cset)
          (i := i) AuthGMWInput.queryOpen (fun w => (aR.onInput i (.queryOpen w)).1) aR fun w => by
            rw [corruptRouter_handle_inl_of_notMem _ _ hi]
            exact congrArg pure (Prod.ext rfl (aR.onInput_queryOpen_snd i w))
        simp only [reactiveSFEHybridHandle, StateT.run, decide_eq_true hr, ↓reduceIte]
        uc_norm [hqo, hI.honestQuery_eq hC hi hr]
      · simp only [reactiveSFEHybridHandle, StateT.run, decide_eq_false hr, Bool.false_eq_true,
          ↓reduceIte, ReactiveSFEState.onInput, hI.sfe_valid.secParam_eq]
        uc_norm

/-- Matched single-step transition for a routed `fAuthGMW` party-port query
`.inr (.inr (.inr (.inl (i, x))))` when `Cset ≠ Finset.univ`. -/
theorem step_corruptAuth {st aR sS sfe} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (i : Fin n) (x : AuthGMWInput n) :
    ∃ rep aR' sS',
      ((reactiveSFEAuthMachine n cfg C κ Cset).handle (.inr (.inr (.inr (.inl (i, x)))))).run
          (st, aR) = pure (rep, (st, aR')) ∧
      ((reactiveSFEIdealMachine n cfg C F κ Cset).handle (.inr (.inr (.inr (.inl (i, x)))))).run
          (sS, sfe) = pure (rep, (sS', sfe)) ∧
      ReactiveSFEInv cfg C κ Cset st aR' sS' sfe := by
  have hnorm := DenseAuthState.normalizeCap_eq_self_of_valid hI.sS_valid
  by_cases hi : i ∈ Cset
  · have hR := rRealM_inr_sub cfg C κ Cset (.inl (i, x)) st aR (auth_inr_inl_mem κ Cset hi x aR)
    by_cases hq : ∃ w, x = .queryOpen w
    · obtain ⟨w, rfl⟩ := hq
      refine ⟨.inr (.inr (.inl (aR.onInput i (.queryOpen w)).1)),
        (aR.onInput i (.queryOpen w)).2, sS, hR,
        rIdealM_inr_of_run cfg C F κ Cset _ _ _ _ _ _ ?_,
        by simpa only [aR.onInput_queryOpen_snd] using hI⟩
      dsimp only [reactiveSFESimHandle, StateT.run]
      simp only [hnorm, hne, hi, ↓reduceIte]
      have hcor := hI.run_corruptOpenReply (F := F) hC hi w
      dsimp only [liftNet, rSfeM] at hcor ⊢
      uc_norm [hcor]
    · obtain ⟨hrep, hI'⟩ := hI.onCorruptInput hi x (fun w h => hq ⟨w, h⟩)
      refine ⟨.inr (.inr (.inl (aR.onInput i x).1)), _, _, hR,
        rIdealM_inr_pure cfg C F κ _ _ _ _ _ _ ?_, hI'⟩
      cases x with
      | queryOpen w => exact absurd ⟨w, rfl⟩ hq
      | _ => simp [reactiveSFESimHandle, StateT.run, hnorm, hne, hi, hrep]
  · exact ⟨.inr (.inr (.inl none)), aR, sS,
      rRealM_inr_sub cfg C κ Cset (.inl (i, x)) st aR (by
        rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi x]
        rfl),
      rIdealM_inr_pure cfg C F κ _ _ _ _ _ _
        (by simp [reactiveSFESimHandle, StateT.run, hnorm, hne, hi]), hI⟩

private theorem sync_back_step {st aR sS sfe} (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    {w : ℕ} (hw : w < reactiveSFECap n cfg C κ) {bq : AuthGMWBackQ n}
    (hbq : reactiveSFEBackQWire? bq = some w) :
    let M := reactiveSFECap n cfg C κ
    let r := w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset
      (fun j => (sfe.inputs.lookup (r, j)).isSome) r w sS
    s₁.Valid M ∧ ReactiveSFESimMatch Cset aR (s₁.toBoundedAuthState M).toAuthState ∧
      (s₁.stepBackdoor M bq).1 = (aR.onBackdoor bq).1 ∧
      ReactiveSFESimMatch Cset (aR.onBackdoor bq).2
        ((s₁.stepBackdoor M bq).2.toBoundedAuthState M).toAuthState := by
  dsimp only
  obtain ⟨hv₁, hsm₁, hcmd, hin, hov⟩ := hI.syncWire hw
  have hcomm := DenseAuthState.stepBackdoor_toAuthState hv₁ bq
  obtain ⟨hrep, hsm₂⟩ := hsm₁.onBackdoor_at hbq hcmd hin hov
  have hsnd : ((DenseAuthState.stepBackdoor (reactiveSFECap n cfg C κ) bq _).2.toBoundedAuthState
      (reactiveSFECap n cfg C κ)).toAuthState = _ := congrArg Prod.snd hcomm
  exact ⟨hv₁, hsm₁, (congrArg Prod.fst hcomm).trans hrep.symm, hsnd.symm ▸ hsm₂⟩

/-- Running `reactiveSFEDeliverWireSync` after a synchronized `deliverWire w op` step on
`w < reactiveSFECap` preserves `ReactiveSFEInv` when `Cset ≠ Finset.univ`. -/
private theorem run_deliverWireSync {st aR sS sfe} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe) {w : ℕ}
    (hw : w < reactiveSFECap n cfg C κ) (op : AuthGMWWireOp n) :
    let M := reactiveSFECap n cfg C κ
    let r := w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset
      (fun j => (sfe.inputs.lookup (r, j)).isSome) r w sS
    let s₂ := (s₁.stepBackdoor M (.deliverWire w op)).2
    ∃ sfe', (rSfeM n cfg F κ Cset).runFrom (liftNet
        (reactiveSFEDeliverWireSync (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset s₁ s₂ w)) sfe =
        pure ((), sfe') ∧
      (s₁.stepBackdoor M (.deliverWire w op)).1 = (aR.onBackdoor (.deliverWire w op)).1 ∧
      ReactiveSFEInv cfg C κ Cset st (aR.onBackdoor (.deliverWire w op)).2 s₂ sfe' := by
  intro M r s₁ s₂
  obtain ⟨hv₁, hsm₁, hrep, hsm₂⟩ := hI.sync_back_step hw (bq := .deliverWire w op) rfl
  have hws {a : AuthGMWState n} {s : DenseAuthState n} (hv : s.Valid M)
      (hsm : ReactiveSFESimMatch Cset a (s.toBoundedAuthState M).toAuthState) :
      (s.wires.getD w none).isSome = (a.wires w).isSome := by
    simpa [DenseAuthState.toAuthState_toBoundedAuthState_of_valid hv] using
      (hsm.wires_isSome w).symm
  have hnone₁ : (s₁.wires.getD w none).isNone = (aR.wires w).isNone := by
    have hns : ∀ o : Option Bool, o.isNone = !o.isSome := fun o => by cases o <;> rfl
    rw [hns, hns, hws (s := s₁) hv₁ hsm₁]
  dsimp only [reactiveSFEDeliverWireSync]
  rw [hnone₁, hws (s := s₂) (hv₁.stepBackdoor _) hsm₂]
  have hr : r < cfg.maxRounds κ :=
    (Nat.div_lt_iff_lt_mul (reactiveSFECodeStride_pos _ _ _ _)).mpr hw
  by_cases hflip : (aR.wires w).isNone = true ∧
      ((aR.onBackdoor (.deliverWire w op)).2.wires w).isSome = true
  · by_cases hmod : w % gmwCodeCap 1 (cfg.wState κ + n * cfg.wIn κ) (C κ).code =
        gmwZeroBarrier 1 (cfg.wState κ + n * cfg.wIn κ)
    · obtain ⟨sfe', hrun, hvt, hdel, hab, hlk⟩ :=
        runFrom_reactiveSFEFlushCorrupt cfg C F Cset s₁ hr hI.sfe_valid
      refine ⟨sfe', ?_, hrep, hI.onDeliverWire_flush hne hw hflip hmod hv₁ hsm₁ (hv₁.stepBackdoor _)
        hsm₂ hvt hdel hab hlk⟩
      simp only [decide_eq_true hmod, hflip.1, hflip.2, Bool.and_self, ↓reduceIte]
      exact hrun
    · refine ⟨sfe, ?_, hrep,
        hI.onDeliverWire_noFlush hne hw hflip hmod (hv₁.stepBackdoor _) hsm₂⟩
      simp only [decide_eq_false hmod, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl
  · have hsame : (aR.onBackdoor (.deliverWire w op)).2 = aR := by
      dsimp only [AuthGMWState.onBackdoor] at hflip ⊢
      split_ifs at hflip ⊢ with hg
      · cases hev : aR.evalWireOp w op with
        | none => rfl
        | some _ =>
          obtain ⟨_, _, _, hwn, _⟩ := hg
          exact absurd ⟨hwn, by simp [hev]⟩ hflip
      · rfl
    refine ⟨sfe, ?_, hrep, ?_⟩
    · rw [ite_eq_right (by simpa [Bool.and_eq_true, and_assoc] using fun _ => hflip)]
      rfl
    · rw [hsame] at hsm₂ ⊢
      exact { hI with sS_valid := hv₁.stepBackdoor _, sm := hsm₂ }

/-- Running `reactiveSFEDeliverOpenSync` after a synchronized `deliverOpen w p` step on
`w < reactiveSFECap` preserves `ReactiveSFEInv` when `Cset ≠ Finset.univ`. -/
private theorem run_deliverOpenSync {st aR sS sfe} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe) {w : ℕ}
    (hw : w < reactiveSFECap n cfg C κ) (p : Fin n) :
    let M := reactiveSFECap n cfg C κ
    let r := w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset
      (fun j => (sfe.inputs.lookup (r, j)).isSome) r w sS
    let s₂ := (s₁.stepBackdoor M (.deliverOpen w p)).2
    ∃ sfe', (rSfeM n cfg F κ Cset).runFrom (liftNet
        (reactiveSFEDeliverOpenSync (cfg.wState κ) (cfg.wIn κ) (C κ).code Cset s₁ s₂ r w p)) sfe =
        pure ((), sfe') ∧
      (s₁.stepBackdoor M (.deliverOpen w p)).1 = (aR.onBackdoor (.deliverOpen w p)).1 ∧
      ReactiveSFEInv cfg C κ Cset st (aR.onBackdoor (.deliverOpen w p)).2 s₂ sfe' := by
  intro M r s₁ s₂
  obtain ⟨hv₁, hsm₁, hrep, hsm₂⟩ := hI.sync_back_step hw (bq := .deliverOpen w p) rfl
  have hr : r < cfg.maxRounds κ :=
    (Nat.div_lt_iff_lt_mul (reactiveSFECodeStride_pos _ _ _ _)).mpr hw
  simp only [reactiveSFEDeliverOpenSync, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD, sm_opened_eq (s := s₁) hv₁ hsm₁ w p,
    sm_opened_eq (s := s₂) (hv₁.stepBackdoor _) hsm₂ _ p]
  by_cases hflip : ((aR.onBackdoor (.deliverOpen w p)).2.opened w p && !aR.opened w p) = true
  · obtain ⟨hnab, hpre, hI'⟩ := hI.onDeliverOpen_flip hne hw p hflip (hv₁.stepBackdoor _) hsm₂
    rw [ite_eq_left hflip, show ∀ b : Bool, (if p ∈ Cset then true else b) =
      (decide (p ∈ Cset) || b) from fun _ => by by_cases hp : p ∈ Cset <;> simp [hp]]
    by_cases hsend : (decide (p ∈ Cset) ||
        (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r p).all fun u =>
          (aR.onBackdoor (.deliverOpen w p)).2.opened u p) = true
    · refine ⟨{ sfe with delivered := (r, p) :: sfe.delivered }, ?_, hrep,
        by simpa only [r, hsend, ↓reduceIte] using hI'⟩
      rw [ite_eq_left hsend]
      dsimp only [queryNet, liftNet]
      uc_norm [rSfeM_inr_inr cfg F κ Cset (.deliver r p) sfe]
      simp [ReactiveSFEState.onBackdoor, hI.sfe_valid.secParam_eq, hr, hnab, hpre, r]
    · refine ⟨sfe, ?_, hrep, by simpa only [r, hsend, Bool.false_eq_true, ↓reduceIte] using hI'⟩
      rw [ite_eq_right hsend]
      rfl
  · refine ⟨sfe, ?_, hrep, ?_⟩
    · rw [ite_eq_right hflip]
      rfl
    · rw [aR.onBackdoor_deliverOpen_eq_self w p hflip] at hsm₂ ⊢
      exact { hI with sS_valid := hv₁.stepBackdoor _, sm := hsm₂ }

/-- Running `reactiveSFESimBackPost` on an in-bounds wire `w < reactiveSFECap` with the true round
submission flags matches `aR.onBackdoor bq` and preserves `ReactiveSFEInv` when
`Cset ≠ Finset.univ`. -/
private theorem run_simBackPost {st aR sS sfe} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe) {bq : AuthGMWBackQ n} {w : ℕ}
    (hbq : reactiveSFEBackQWire? bq = some w) (hw : w < reactiveSFECap n cfg C κ) :
    ∃ sS' sfe', (rSfeM n cfg F κ Cset).runFrom (liftNet
        (reactiveSFESimBackPost (reactiveSFECap n cfg C κ) (cfg.wState κ) (cfg.wIn κ) (C κ).code
          Cset bq w sS (fun j => (sfe.inputs.lookup
            (w / gmwCodeCap 1 (cfg.wState κ + n * cfg.wIn κ) (C κ).code, j)).isSome))) sfe =
        pure (((.inr (.inr (.inr (aR.onBackdoor bq).1)) : ReactiveSFERealR n), sS'), sfe') ∧
      ReactiveSFEInv cfg C κ Cset st (aR.onBackdoor bq).2 sS' sfe' := by
  let r := w / gmwCodeCap 1 (cfg.wState κ + n * cfg.wIn κ) (C κ).code
  let s₂ := (reactiveSFESyncWire (reactiveSFECap n cfg C κ) (cfg.wState κ) (cfg.wIn κ) (C κ).code
    Cset (fun j => (sfe.inputs.lookup (r, j)).isSome) r w sS).stepBackdoor
    (reactiveSFECap n cfg C κ) bq
  cases bq with
  | abort => cases hbq
  | deliverWire _ op =>
    obtain rfl := Option.some.inj hbq
    obtain ⟨sfe', hrun, hrep, hI'⟩ := hI.run_deliverWireSync (F := F) hne hw op
    refine ⟨_, sfe', ?_, hI'⟩
    dsimp only [reactiveSFESimBackPost, reactiveSFECodeStride, liftNet] at hrun hrep ⊢
    uc_norm [hrun, hrep]
  | deliverOpen _ p =>
    obtain rfl := Option.some.inj hbq
    obtain ⟨sfe', hrun, hrep, hI'⟩ := hI.run_deliverOpenSync (F := F) hne hw p
    refine ⟨_, sfe', ?_, hI'⟩
    dsimp only [reactiveSFESimBackPost, reactiveSFECodeStride, liftNet] at hrun hrep ⊢
    uc_norm [hrun, hrep]
  | queryWire _ _ | queryOpen _ _ =>
    obtain ⟨hv₁, _, hrep, hsm₂⟩ := hI.sync_back_step hw hbq
    refine ⟨s₂.2, sfe, ?_, ?_⟩
    · dsimp only [s₂, r, reactiveSFESimBackPost, reactiveSFECodeStride, liftNet] at hrep ⊢
      uc_norm [hrep]
    · dsimp only [AuthGMWState.onBackdoor] at hsm₂ ⊢
      split_ifs at hsm₂ ⊢ <;> exact { hI with sS_valid := hv₁.stepBackdoor _, sm := hsm₂ }

private theorem step_backdoor_oob {st aR sS sfe} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe) {bq : AuthGMWBackQ n} {w : ℕ}
    (hbq : reactiveSFEBackQWire? bq = some w) (hw : ¬ w < reactiveSFECap n cfg C κ) :
    ∃ sS' sfe',
      ((reactiveSFEIdealMachine n cfg C F κ Cset).handle (.inr (.inr (.inr (.inr bq))))).run
          (sS, sfe) = pure (.inr (.inr (.inr (aR.onBackdoor bq).1)), (sS', sfe')) ∧
      ReactiveSFEInv cfg C κ Cset st (aR.onBackdoor bq).2 sS' sfe' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (DenseAuthState.stepBackdoor_toAuthState hI.sS_valid bq)
  dsimp only [Prod.map, id_eq] at h1 h2
  have hcapS : (sS.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState.cap =
      reactiveSFECap n cfg C κ := by
    rw [DenseAuthState.toAuthState_toBoundedAuthState_of_valid hI.sS_valid]
  refine ⟨(sS.stepBackdoor (reactiveSFECap n cfg C κ) bq).2, sfe,
    rIdealM_inr_pure cfg C F κ Cset _ _ _ _ _ ?_, ?_⟩
  · simp only [reactiveSFESimHandle, StateT.run, reactiveSFESimBack,
      DenseAuthState.normalizeCap_eq_self_of_valid hI.sS_valid, hne, hbq, hw, ↓reduceIte, h1]
    cases bq <;> cases hbq <;>
      simp [AuthGMWState.onBackdoor, hI.cap_eq, hcapS, hw, hI.sm.aborted_eq]
  · have hsm' : ReactiveSFESimMatch Cset aR ((sS.stepBackdoor (reactiveSFECap n cfg C κ)
        bq).2.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState := by
      rw [h2]
      cases bq <;> cases hbq <;> simpa [AuthGMWState.onBackdoor, hcapS, hw] using hI.sm
    cases bq <;> cases hbq <;> simpa [AuthGMWState.onBackdoor, hI.cap_eq, hw] using
      { hI with sS_valid := hI.sS_valid.stepBackdoor _, sm := hsm' }

/-- Matched single-step transition for an `fAuthGMW` backdoor query `.inr (.inr (.inr (.inr bq)))`
when `Cset ≠ Finset.univ`. -/
theorem step_backdoor {st aR sS sfe} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe) (bq : AuthGMWBackQ n) :
    ∃ sS' sfe',
      ((reactiveSFEAuthMachine n cfg C κ Cset).handle (.inr (.inr (.inr (.inr bq))))).run
          (st, aR) = pure (.inr (.inr (.inr (aR.onBackdoor bq).1)), (st, (aR.onBackdoor bq).2)) ∧
      ((reactiveSFEIdealMachine n cfg C F κ Cset).handle (.inr (.inr (.inr (.inr bq))))).run
          (sS, sfe) = pure (.inr (.inr (.inr (aR.onBackdoor bq).1)), (sS', sfe')) ∧
      ReactiveSFEInv cfg C κ Cset st (aR.onBackdoor bq).2 sS' sfe' := by
  have hnorm := DenseAuthState.normalizeCap_eq_self_of_valid hI.sS_valid
  refine Exists.imp (fun _ => Exists.imp fun _ =>
    And.intro (rRealM_inr_sub cfg C κ Cset (.inr bq) st aR (auth_inr_inr κ Cset bq aR))) ?_
  cases hbq : reactiveSFEBackQWire? bq with
  | none =>
    cases bq <;> cases hbq
    by_cases hCne : Cset.Nonempty
    · refine ⟨{ sS with aborted := true }, { sfe with aborted := true },
        rIdealM_inr_of_run cfg C F κ Cset _ _ _ _ _ _ ?_, hI.onAbort hCne⟩
      rw [AuthGMWState.onBackdoor_abort_of_canAbort (hI.canAbort_eq.trans (decide_eq_true hCne))]
      simp only [reactiveSFESimHandle, StateT.run, reactiveSFESimBack, reactiveSFEBackQWire?,
        hnorm, hne, hCne, ↓reduceIte]
      dsimp only [queryNet, liftNet]
      uc_norm [rSfeM_inr_inr cfg F κ Cset .abort sfe]
      simp only [ReactiveSFEState.onBackdoor, hI.sfe_valid.canAbort_eq, decide_eq_true hCne,
        ↓reduceIte]
      rfl
    · have ha := AuthGMWState.onBackdoor_abort_of_not_canAbort
        (hI.canAbort_eq.trans (decide_eq_false hCne))
      exact ⟨sS, sfe, rIdealM_inr_pure cfg C F κ Cset _ _ _ _ _ (by
        simp [reactiveSFESimHandle, StateT.run, reactiveSFESimBack, reactiveSFEBackQWire?,
          hnorm, hne, hCne, ha]), by simpa [ha] using hI⟩
  | some w =>
    by_cases hw : w < reactiveSFECap n cfg C κ
    · let r := w / gmwCodeCap 1 (cfg.wState κ + n * cfg.wIn κ) (C κ).code
      have hr : r < cfg.maxRounds κ :=
        (Nat.div_lt_iff_lt_mul (reactiveSFECodeStride_pos _ _ _ _)).mpr hw
      have hp : (rSfeM n cfg F κ Cset).runFrom (liftNet (reactiveSFEPollSubmitted n r)) sfe =
          pure (fun j => (sfe.inputs.lookup (r, j)).isSome, sfe) := by
        dsimp only [reactiveSFEPollSubmitted, queryNet, liftNet]
        uc_norm [rSfeM_inr_inr cfg F κ Cset (.query r) sfe]
        simp only [ReactiveSFEState.onBackdoor, ReactiveSFEState.roundStatus,
          hI.sfe_valid.secParam_eq, decide_eq_true hr, ↓reduceIte]
        rfl
      obtain ⟨sS', sfe', hpr, hI'⟩ := hI.run_simBackPost (F := F) hne hbq hw
      refine ⟨sS', sfe', rIdealM_inr_of_run cfg C F κ Cset _ _ _ _ _ _ ?_, hI'⟩
      simp only [reactiveSFESimHandle, StateT.run, reactiveSFESimBack, hnorm, hne, hbq, hw,
        ↓reduceIte]
      dsimp only [liftNet, r] at hp hpr ⊢
      uc_norm [hp, hpr]
    · exact hI.step_backdoor_oob hne hbq hw

end Partial

end ReactiveSFEInv

/-! ### Full-corruption single-step transition -/

/-- Under full corruption (`Cset = Finset.univ`, including `n = 0`), every activation of
`reactiveSFEAuthMachine` and `reactiveSFEIdealMachine` matches deterministically with zero ideal
queries, keeping `aR = (sS.toBoundedAuthState M).toAuthState`. -/
theorem reactiveSFE_step_univ {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool) (κ : ℕ)
    (q : (Fin n × ReactiveSFEInput) ⊕ ReactiveSFERealQ n)
    (st : List (ℕ × Fin n)) (sS : DenseAuthState n) (sfe : ReactiveSFEState n)
    (hv : sS.Valid (reactiveSFECap n cfg C κ)) :
    ∃ rep st' sS',
      ((reactiveSFEAuthMachine n cfg C κ Finset.univ).handle q).run
          (st, (sS.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState) =
        pure (rep, (st', (sS'.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState)) ∧
      ((reactiveSFEIdealMachine n cfg C F κ Finset.univ).handle q).run (sS, sfe) =
        pure (rep, (sS', sfe)) ∧
      sS'.Valid (reactiveSFECap n cfg C κ) := by
  have hnorm := DenseAuthState.normalizeCap_eq_self_of_valid hv
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟩ | (⟨i, x⟩ | bq)))
  · exact ⟨none, st, sS,
      congrArg (StateT.run · _) (corruptRouter_handle_inl_of_mem _ _ (Finset.mem_univ i) x),
      congrArg (StateT.run · _) (execMachine_handle_inl_of_mem _ _ _ _ (Finset.mem_univ i) x), hv⟩
  · obtain ⟨st', _, hR⟩ := reactiveSFEAuthMachine_handle_inr_inl cfg C κ Finset.univ i x st _
    exact ⟨.inl none, st', sS, hR,
      rIdealM_inr_pure cfg C F κ _ _ _ _ _ _ (by simp [reactiveSFESimHandle, StateT.run, hnorm]),
      hv⟩
  · exact ⟨.inr (.inl ()), st, sS, reactiveSFEAuthMachine_handle_inr_unit cfg C κ _ st _,
      rIdealM_inr_pure cfg C F κ _ _ _ _ _ _ (by simp [reactiveSFESimHandle, StateT.run, hnorm]),
      hv⟩
  · have hcomm := DenseAuthState.stepInput_toAuthState hv i x
    have h1 : (sS.stepInput (reactiveSFECap n cfg C κ) i x).1 =
        ((sS.toBoundedAuthState _).toAuthState.onInput i x).1 := congrArg Prod.fst hcomm
    have h2 : ((sS.stepInput (reactiveSFECap n cfg C κ) i x).2.toBoundedAuthState
        (reactiveSFECap n cfg C κ)).toAuthState = _ := congrArg Prod.snd hcomm
    refine ⟨.inr (.inr (.inl (sS.stepInput (reactiveSFECap n cfg C κ) i x).1)), st,
      (sS.stepInput (reactiveSFECap n cfg C κ) i x).2,
      rRealM_inr_sub cfg C κ _ (.inl (i, x)) st _ ?_,
      rIdealM_inr_pure cfg C F κ _ _ _ _ _ _ (by simp [reactiveSFESimHandle, StateT.run, hnorm]),
      hv.stepInput i x⟩
    rw [h1, h2]
    exact auth_inr_inl_mem κ Finset.univ (Finset.mem_univ i) x _
  · have hcomm := DenseAuthState.stepBackdoor_toAuthState hv bq
    have h1 : (sS.stepBackdoor (reactiveSFECap n cfg C κ) bq).1 =
        ((sS.toBoundedAuthState _).toAuthState.onBackdoor bq).1 := congrArg Prod.fst hcomm
    have h2 : ((sS.stepBackdoor (reactiveSFECap n cfg C κ) bq).2.toBoundedAuthState
        (reactiveSFECap n cfg C κ)).toAuthState = _ := congrArg Prod.snd hcomm
    refine ⟨.inr (.inr (.inr (sS.stepBackdoor (reactiveSFECap n cfg C κ) bq).1)), st,
      (sS.stepBackdoor (reactiveSFECap n cfg C κ) bq).2,
      rRealM_inr_sub cfg C κ _ (.inr bq) st _ ?_,
      rIdealM_inr_pure cfg C F κ _ _ _ _ _ _ (by simp [reactiveSFESimHandle, StateT.run, hnorm]),
      hv.stepBackdoor bq⟩
    rw [h1, h2]
    exact auth_inr_inr κ Finset.univ bq _

end Cslib.Crypto.Protocols.UC

end
