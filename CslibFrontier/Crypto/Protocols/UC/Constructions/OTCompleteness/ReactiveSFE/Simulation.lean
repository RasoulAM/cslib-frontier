/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulator
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimStep
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Exact Zero-Error Simulation for Multi-Round Reactive SFE over `fAuthGMWWord`

Original library proof (no cited external theorem; part of `#1212` and `#5285`) establishing exact
zero-error `ProbComp.eval` equality between `reactiveSFEProtocol n cfg C` (over `fAuthGMWWord`) and
`fReactiveSFE n cfg F` with `reactiveSFESim n cfg C` (and `compSim (reactiveSFESim n cfg C) A` for
arbitrary, possibly unbounded, adversaries `A`), for every `n : ℕ` (including `n = 0`), every static
corruption set `Cset` (including `∅`, dishonest majority, and `Finset.univ`), every environment `Z`,
every `κ`, and every auxiliary word `z`, whenever `C κ` computes the padded output bits of
`F (κ, ·)`.

After replacing `fAuthGMWWord` with `fAuthGMW` via `eval_exec_reactiveSFEProtocol_eq_fAuthGMW`, the
proof runs a direct deterministic step-by-step bisimulation (`Machine.runFrom_intertwine`) using the
single-activation transitions of `ReactiveSFE.SimStep` and the coupling invariant `ReactiveSFEInv`
of `ReactiveSFE.Coupling`:

* When `Cset = Finset.univ` (which covers `n = 0`), `reactiveSFE_step_univ` tracks `AuthGMWState`
  exactly with zero ideal queries.
* When `Cset ≠ Finset.univ`, `ReactiveSFEInv` keeps public flags, wire definedness, and
  corrupted-party slots equal while refreshing honest slots lazily on the single queried wire via
  `reactiveSFESyncWire`, flushing extracted corrupted inputs when a round's zero barrier flips, and
  releasing ideal round outputs via `reactiveSFEDeliverOpenSync`.

Static-corruption, single-session, pull-based UC model (not ITM UC [Canetti2020]); no computational
hardness assumptions and no uniformity premise on `cfg` or `C`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_reactiveSFE_eq`: exact dummy-adversary execution equality.
* `Cslib.Crypto.Protocols.UC.eval_exec_reactiveSFE_compSim_eq`: exact general-adversary execution
  equality via `compSim`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability

section Exec

variable (n : ℕ) (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool} (κ : ℕ)

private theorem exec_reactiveSFE_of_step (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFERealQ n) (ReactiveSFERealR n)) (z : List Bool)
    (Rel : (reactiveSFEAuthMachine n cfg C κ Cset).State →
      (reactiveSFEIdealMachine n cfg C F κ Cset).State → Prop)
    (hinit : Rel (([], { cap := reactiveSFECap n cfg C κ, canAbort := decide Cset.Nonempty }) :
        List (ℕ × Fin n) × AuthGMWState n)
      (DenseAuthState.empty (reactiveSFECap n cfg C κ) (decide Cset.Nonempty),
        { secParam := κ, canAbort := decide Cset.Nonempty }))
    (hstep : ∀ q rSt iSt, Rel rSt iSt → ∃ rep rSt' iSt',
      ((reactiveSFEAuthMachine n cfg C κ Cset).handle q).run rSt = pure (rep, rSt') ∧
      ((reactiveSFEIdealMachine n cfg C F κ Cset).handle q).run iSt = pure (rep, iSt') ∧
      Rel rSt' iSt') :
    exec (compose (reactiveSFEHybrid n cfg C) (fAuthGMW n (reactiveSFECap n cfg C)).toProtocol)
        (dummyAdversary n _ _) Cset Z κ z =
      exec (fReactiveSFE n cfg F).toProtocol (reactiveSFESim n cfg C) Cset Z κ z := by
  let r₀ : (reactiveSFEAuthMachine n cfg C κ Cset).State :=
    (([], { cap := reactiveSFECap n cfg C κ, canAbort := decide Cset.Nonempty }) :
      List (ℕ × Fin n) × AuthGMWState n)
  let i₀ : (reactiveSFEIdealMachine n cfg C F κ Cset).State :=
    (DenseAuthState.empty (reactiveSFECap n cfg C κ) (decide Cset.Nonempty),
      ({ secParam := κ, canAbort := decide Cset.Nonempty } : ReactiveSFEState n))
  have hRi : (reactiveSFEAuthMachine n cfg C κ Cset).init = pure r₀ := by
    dsimp only [r₀, reactiveSFEAuthMachine, corruptRouter, compose, Machine.comp, hybridWrap,
      hybridWrapWith, reactiveSFEHybrid, IdealFunctionality.toProtocol, fAuthGMW]
    uc_norm
  have hIi : (reactiveSFEIdealMachine n cfg C F κ Cset).init = pure i₀ := by
    dsimp only [i₀, reactiveSFEIdealMachine, execMachine, Machine.comp, liftAdversary,
      corruptRouter, reactiveSFESim, IdealFunctionality.toProtocol, fReactiveSFE]
    uc_norm
  have hlink (M : Machine OracleSpec.empty _) (s₀ : M.State) (hi : M.init = pure s₀) :
      M.link (Z κ z) = M.runFrom (Z κ z) s₀ >>= fun a => pure a.1 := by
    rw [Machine.link, hi, ProbOracleComp.sample_pure, pure_bind, ← bind_pure_comp]
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run]
  refine congrArg _ ((hlink _ r₀ hRi).trans (Eq.trans ?_ (hlink _ i₀ hIi).symm))
  refine Machine.runFrom_intertwine _ _ (fun _ => True) Rel (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ _ hinit (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    fun q rSt iSt _ _ _ hR hcont => ?_
  obtain ⟨rep, rSt', iSt', h1, h2, hR'⟩ := hstep q rSt iSt hR
  rw [h1, h2, pure_bind, pure_bind]
  exact hcont rep rSt' iSt' hR'

/-- **Exact zero-error execution equality (dummy adversary):** for every `n : ℕ` (including
`n = 0`), transition-circuit family `C` computing the padded output bits of `F (κ, ·)`, static
corruption set `Cset`, environment `Z`, and auxiliary word `z`, `reactiveSFEProtocol n cfg C` (over
`fAuthGMWWord`) with `dummyAdversary` has the exact same `ProbComp.eval` output law as
`fReactiveSFE n cfg F` with `reactiveSFESim n cfg C`. -/
theorem eval_exec_reactiveSFE_eq
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFERealQ n) (ReactiveSFERealR n)) (z : List Bool) :
    (exec (reactiveSFEProtocol n cfg C) (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol (reactiveSFESim n cfg C) Cset Z κ z).eval := by
  rw [eval_exec_reactiveSFEProtocol_eq_fAuthGMW]
  refine congrArg ProbComp.eval ?_
  by_cases hne : Cset = Finset.univ
  · subst hne
    have h0 (M : ℕ) (b : Bool) : ({ cap := M, canAbort := b } : AuthGMWState n) =
        ((DenseAuthState.empty M b).toBoundedAuthState M).toAuthState := by
      simp [DenseAuthState.toBoundedAuthState_empty, BoundedAuthState.toAuthState]
    refine exec_reactiveSFE_of_step n cfg C κ Finset.univ Z z
      (fun rSt iSt => iSt.1.Valid (reactiveSFECap n cfg C κ) ∧
        rSt.2 = (iSt.1.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState)
      ⟨DenseAuthState.valid_empty _ _, h0 _ _⟩ ?_
    rintro q ⟨st, aR⟩ ⟨sS, sfe⟩ ⟨hv, ha⟩
    dsimp only at hv ha
    subst ha
    obtain ⟨rep, st', sS', hR, hI, hv'⟩ := reactiveSFE_step_univ cfg C F κ q st sS sfe hv
    exact ⟨rep, (st', _), (sS', sfe), hR, hI, hv', rfl⟩
  · refine exec_reactiveSFE_of_step n cfg C κ Cset Z z
      (fun rSt iSt => ReactiveSFEInv cfg C κ Cset rSt.1 rSt.2 iSt.1 iSt.2)
      (ReactiveSFEInv.init cfg C κ Cset) ?_
    rintro q ⟨st, aR⟩ ⟨sS, sfe⟩ hI
    have hnorm := DenseAuthState.normalizeCap_eq_self_of_valid hI.sS_valid
    have hIdP (nq : ReactiveSFERealQ n) (rep : ReactiveSFERealR n)
        (h : (reactiveSFESimHandle n cfg C κ Cset nq).run sS =
          pure (rep, DenseAuthState.normalizeCap (reactiveSFECap n cfg C κ) sS)) :
        ((reactiveSFEIdealMachine n cfg C F κ Cset).handle (.inr nq)).run (sS, sfe) =
          pure (rep, (sS, sfe)) := by
      change (fun ((r, a), b) => (r, (a, b))) <$>
        (corruptRouter Cset ((fReactiveSFE n cfg F).toProtocol κ Cset)).runFrom
          (liftNet ((reactiveSFESimHandle n cfg C κ Cset nq).run sS)) sfe = _
      rw [h, show DenseAuthState.normalizeCap (reactiveSFECap n cfg C κ) sS = sS from hnorm]
      rfl
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟩ | (⟨i, x⟩ | bq)))
    · obtain ⟨rep, st', aR', sfe', hR, hId, hI'⟩ := hI.step_honest (F := F) hC i x
      exact ⟨rep, (st', aR'), (sS, sfe'), hR, hId, hI'⟩
    · obtain ⟨st', hst', hR⟩ := reactiveSFEAuthMachine_handle_inr_inl cfg C κ Cset i x st aR
      exact ⟨.inl none, (st', aR), (sS, sfe), hR, hIdP _ _ rfl,
        { hI with
          honest_sub := fun r hr h hh => (hst' r h hh).trans (hI.honest_sub r hr h hh)
          honest_cmd := fun w hw h hh => by simpa only [hst' _ h hh] using hI.honest_cmd w hw h hh
          honest_ov := fun w hw p h hh => by
            simpa only [hst' _ h hh] using hI.honest_ov w hw p h hh }⟩
    · exact ⟨.inr (.inl ()), (st, aR), (sS, sfe),
        reactiveSFEAuthMachine_handle_inr_unit cfg C κ Cset st aR, hIdP _ _ rfl, hI⟩
    · obtain ⟨rep, aR', sS', hR, hId, hI'⟩ := hI.step_corruptAuth (F := F) hne hC i x
      exact ⟨rep, (st, aR'), (sS', sfe), hR, hId, hI'⟩
    · obtain ⟨sS', sfe', hR, hId, hI'⟩ := hI.step_backdoor (F := F) hne bq
      exact ⟨_, (st, _), (sS', sfe'), hR, hId, hI'⟩

end Exec

/-- **Exact zero-error execution equality (general adversary):** for every `n : ℕ` (including
`n = 0`), transition-circuit family `C` computing the padded output bits of `F (κ, ·)`, arbitrary
(possibly unbounded) adversary `A`, static corruption set `Cset`, environment `Z`, and auxiliary
word `z`, `reactiveSFEProtocol n cfg C` (over `fAuthGMWWord`) with `A` has the exact same
`ProbComp.eval` output law as `fReactiveSFE n cfg F` with `compSim (reactiveSFESim n cfg C) A`. -/
theorem eval_exec_reactiveSFE_compSim_eq (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveSFEProtocol n cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESim n cfg C) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy, eval_exec_reactiveSFE_eq n cfg C κ hC, ← exec_compSim]

end Cslib.Crypto.Protocols.UC

end
