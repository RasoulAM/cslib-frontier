/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
import CslibFrontier.Crypto.Protocols.UC.Machine.Execution

/-!
# Single-Activation Rules and Slot Invariants for Heterogeneous Multi-Session UC

Library infrastructure (no cited theorem) supporting
`CslibFrontier.Crypto.Protocols.UC.HetMultiSession` without enlarging its public rebuild cone:
exact `StateT.run` reduction rules for the outer and subroutine network ports of
`Cslib.Crypto.Protocols.UC.pkgComposeHetFamily`, together with a single-slot state-invariant
preservation lemma for `Cslib.Crypto.Protocols.UC.hetSessionRouter` over `OracleComp.support`.

## Main results

* `Cslib.Crypto.Protocols.UC.pkgComposeHetFamily_handle_outer_run`: unfolds an outer network
  activation `.inr (.outer q)` of `pkgComposeHetFamily` into running the lifted outer handler
  against `hetSessionRouter` and tagging the reply with `Sum.inl`.
* `Cslib.Crypto.Protocols.UC.pkgComposeHetFamily_handle_sub_run`: unfolds a subroutine network
  activation `.inr (.sub j subQ)` of `pkgComposeHetFamily` into running only session `j`'s
  `corruptRouter`, tagging the reply with `Sum.inr (P.inj j ·)`, and updating slot `j`.
* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_composeHetFamily_outer`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_composeHetFamily_sub`: closed `PMF` evaluation
  rules for outer and subroutine network activations of
  `corruptRouter C (composeHetFamily ρ σ κ C)`.
* `Cslib.Crypto.Protocols.UC.hetSessionRouter_runFrom_preserves_slot`: running any program against
  `hetSessionRouter C σ` preserves an invariant on slot `j₀` whenever every activation of `σ j₀`
  preserves it on `OracleComp.support`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- Running an outer network query `.inr (.outer q)` on `pkgComposeHetFamily P ρ σ κ C` runs the
lifted outer handler of `ρ κ C` against `hetSessionRouter` and tags the reply with `Sum.inl`. -/
theorem pkgComposeHetFamily_handle_outer_run {m n : ℕ} {In Out NetQ NetR OuterR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} (P : MultiReplyPkg m SubOut NR OuterR)
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n)) (q : NetQ)
    (st : (ρ κ C).State) (sl : (hetSessionRouter C fun i => σ i κ C).State) :
    ((pkgComposeHetFamily P ρ σ κ C).handle (.inr (.outer q))).run (st, sl) =
      (fun ((r, st'), sl') => ((Sum.inl r : NetR ⊕ OuterR), (st', sl'))) <$>
        (hetSessionRouter C fun i => σ i κ C).runFrom
          (liftHetMultiParty (((ρ κ C).handle (.inr q)).run st)) sl := by
  change (fun x => (x.1.1, (x.1.2, x.2))) <$>
      (hetSessionRouter C fun i => σ i κ C).runFrom
        (liftHetMultiParty ((Sum.inl <$> (ρ κ C).handle (.inr q)).run st)) sl = _
  rw [StateT.run_map, liftHetMultiParty_map, Machine.runFrom_map, Functor.map_map]
  rfl

/-- Running a subroutine network query `.inr (.sub j subQ)` on `pkgComposeHetFamily P ρ σ κ C` runs
only session `j`'s `corruptRouter`, tags the reply with `Sum.inr (P.inj j ·)`, leaves the outer
state `st` unchanged, and updates slot `j` of the session-state tuple. -/
theorem pkgComposeHetFamily_handle_sub_run {m n : ℕ} {In Out NetQ NetR OuterR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} (P : MultiReplyPkg m SubOut NR OuterR)
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n)) (j : Fin m) (subQ : RoutedNetQ n (SubIn j) (NQ j))
    (st : (ρ κ C).State) (sl : (hetSessionRouter C fun i => σ i κ C).State) :
    ((pkgComposeHetFamily P ρ σ κ C).handle (.inr (.sub j subQ))).run (st, sl) =
      (fun (r, sj') => ((Sum.inr (P.inj j r) : NetR ⊕ OuterR), (st, Function.update sl j sj'))) <$>
        (((corruptRouter C (σ j κ C)).handle (.inr subQ)).run (sl j)) := by
  let M := hetSessionRouter C fun i => σ i κ C
  let q : (i : Fin m) × ((Fin n × SubIn i) ⊕ RoutedNetQ n (SubIn i) (NQ i)) := ⟨j, Sum.inr subQ⟩
  let g : RoutedNetR (SubOut j) (NR j) → NetR ⊕ OuterR := fun r => Sum.inr (P.inj j r)
  let dspec := hetSessionSpec n SubIn SubOut
    (fun i => RoutedNetQ n (SubIn i) (NQ i)) (fun i => RoutedNetR (SubOut i) (NR i))
  have h1 : (StateT.lift (g <$> ProbOracleComp.query (spec := dspec) q)).run st =
      (fun r => (g r, st)) <$> ProbOracleComp.query (spec := dspec) q := by
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
  have h2 : (fun x : ((NetR ⊕ OuterR) × (ρ κ C).State) × M.State => (x.1.1, (x.1.2, x.2))) <$>
        M.runFrom ((fun r => (g r, st)) <$> ProbOracleComp.query (spec := dspec) q) sl =
      (fun (r, sj') => (g r, (st, Function.update sl j sj'))) <$>
        (((corruptRouter C (σ j κ C)).handle (.inr subQ)).run (sl j)) := by
    rw [Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
    exact Functor.map_map _ _ _
  exact (congrArg (fun p => (fun x => (x.1.1, (x.1.2, x.2))) <$> M.runFrom p sl) h1).trans h2

/-- Closed evaluation of an outer network query `.inr (.inr (.outer q))` on
`corruptRouter C (composeHetFamily ρ σ κ C)`: runs the lifted outer handler of `ρ κ C` against
`hetSessionRouter` and wraps the reply in `.inr (.inl ·)`. -/
theorem closeEval_corruptRouter_composeHetFamily_outer {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n)) (q : NetQ) (st : (ρ κ C).State)
    (sl : (j : Fin m) → (σ j κ C).State) :
    Machine.closeEval (((corruptRouter C (composeHetFamily ρ σ κ C)).handle
        (.inr (.inr (.outer q)))).run (st, sl)) =
      (Machine.closeEval ((hetSessionRouter C fun j => σ j κ C).runFrom
        (liftHetMultiParty (((ρ κ C).handle (.inr q)).run st)) sl)).map
          fun ((r, st'), sl') => (.inr (.inl r), (st', sl')) :=
  (closeEval_corruptRouter_inr_inr C (composeHetFamily ρ σ κ C) (.outer q) (st, sl)).trans
    ((congrArg (PMF.map _) ((congrArg Machine.closeEval
      (pkgComposeHetFamily_handle_outer_run (hetReplyPkg m SubOut NR) ρ σ κ C q st sl)).trans
      (Machine.closeEval_map _ _))).trans (PMF.map_comp _ _ _))

/-- Closed evaluation of a subroutine network query `.inr (.inr (.sub j q))` on
`corruptRouter C (composeHetFamily ρ σ κ C)`: runs only session `j`'s `corruptRouter`, wraps the
reply in `.inr (.inr ⟨j, ·⟩)`, leaves the outer state `st` unchanged, and updates slot `j`. -/
theorem closeEval_corruptRouter_composeHetFamily_sub {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n)) (j : Fin m) (q : RoutedNetQ n (SubIn j) (NQ j))
    (st : (ρ κ C).State) (sl : (j : Fin m) → (σ j κ C).State) :
    Machine.closeEval (((corruptRouter C (composeHetFamily ρ σ κ C)).handle
        (.inr (.inr (.sub j q)))).run (st, sl)) =
      (Machine.closeEval (((corruptRouter C (σ j κ C)).handle (.inr q)).run (sl j))).map
        fun (r, sj') => (.inr (.inr ⟨j, r⟩), (st, Function.update sl j sj')) :=
  (closeEval_corruptRouter_inr_inr C (composeHetFamily ρ σ κ C) (.sub j q) (st, sl)).trans
    ((congrArg (PMF.map _) ((congrArg Machine.closeEval
      (pkgComposeHetFamily_handle_sub_run (hetReplyPkg m SubOut NR) ρ σ κ C j q st sl)).trans
      (Machine.closeEval_map _ _))).trans (PMF.map_comp _ _ _))

/-- Running any program against `hetSessionRouter C σ` preserves a state invariant `inv` on slot
`j₀` whenever every activation of `σ j₀` preserves `inv` on `OracleComp.support`. Queries directed
to other slots `j ≠ j₀` and queries rejected by `corruptRouter C` leave slot `j₀` unchanged. -/
theorem hetSessionRouter_runFrom_preserves_slot {m n : ℕ}
    {SubIn SubOut NQ NR : Fin m → Type} (C : Finset (Fin n))
    (σ : (j : Fin m) →
      Machine OracleSpec.empty (protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j)))
    (j₀ : Fin m) (inv : (σ j₀).State → Prop)
    (hstep : ∀ q (s : (σ j₀).State)
      (y : protocolSpec n (SubIn j₀) (SubOut j₀) (NQ j₀) (NR j₀) q × (σ j₀).State),
      inv s → y ∈ OracleComp.support (((σ j₀).handle q).run s) → inv y.2)
    {α : Type}
    (prog : ProbOracleComp (hetSessionSpec n SubIn SubOut
      (fun j => RoutedNetQ n (SubIn j) (NQ j))
      (fun j => RoutedNetR (SubOut j) (NR j))) α)
    (sl : (hetSessionRouter C σ).State) (hsl : inv (sl j₀))
    {x : α × (hetSessionRouter C σ).State}
    (hx : x ∈ OracleComp.support ((hetSessionRouter C σ).runFrom prog sl)) :
    inv (x.2 j₀) := by
  let R := hetSessionRouter C σ
  induction prog using ProbOracleComp.induction generalizing sl with
  | pure _ => exact (Prod.mk.inj (R.mem_support_runFrom_pure.mp hx)).2 ▸ hsl
  | sample_bind _ _ ih =>
    obtain ⟨⟨u, sl₁⟩, hu, hrest⟩ := R.mem_support_runFrom_bind.mp hx
    have hsl₁ : sl₁ = sl := ((R.mem_support_runFrom_sample _ sl).mp hu).2
    exact ih u sl₁ (hsl₁ ▸ hsl) hrest
  | query_bind q _ ih =>
    rcases q with ⟨j, sq⟩
    obtain ⟨⟨r, sl₁⟩, hq, hrest⟩ := R.mem_support_runFrom_bind.mp hx
    rw [Machine.runFrom_query] at hq
    obtain ⟨⟨rj, sj'⟩, hsj, hmk⟩ := OracleComp.mem_supportWith_map_iff.mp hq
    have hsl₁ : sl₁ = Function.update sl j sj' := (Prod.mk.inj hmk).2.symm
    refine ih r sl₁ ?_ hrest
    rw [hsl₁]
    let slf : (i : Fin m) → (corruptRouter C (σ i)).State := sl
    by_cases hj : j = j₀
    · subst hj
      refine Eq.mpr (congrArg inv (Function.update_self j sj' slf)) ?_
      have hmap {q₀} {γ : Type}
          (f : protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j) q₀ → γ)
          {s s' : (σ j).State} {r' : γ} (hs : inv s)
          (h : (r', s') ∈ OracleComp.support ((f <$> (σ j).handle q₀).run s)) : inv s' := by
        rw [StateT.run_map] at h
        obtain ⟨⟨r₀, s₀⟩, hr₀, heq⟩ := OracleComp.mem_supportWith_map_iff.mp h
        exact (Prod.mk.inj heq).2 ▸ hstep q₀ s (r₀, s₀) hs hr₀
      dsimp only [corruptRouter, routeNet] at hsj
      rcases sq with ⟨i, inp⟩ | (⟨i, inp⟩ | bq)
      · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hsj
        · exact (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hsj)).2 ▸ hsl
        · exact hstep (.inl (i, inp)) (sl j) (rj, sj') hsl hsj
      · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hsj
        · exact hmap (q₀ := .inl (i, inp)) Sum.inl hsl hsj
        · exact (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hsj)).2 ▸ hsl
      · exact hmap (q₀ := .inr bq) Sum.inr hsl hsj
    · exact Eq.mpr (congrArg inv (Function.update_of_ne (Ne.symm hj) sj' slf)) hsl

end Cslib.Crypto.Protocols.UC

end
