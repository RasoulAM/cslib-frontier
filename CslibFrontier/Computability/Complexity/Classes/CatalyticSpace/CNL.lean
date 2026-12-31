/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.PL
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView

/-!
# Nondeterministic catalytic space (`CNSPACE`, `coCNSPACE`, `CNL`, `coCNL`)

Formalizes nondeterministic catalytic space (`Cslib.Complexity.CNSPACE`,
`Cslib.Complexity.coCNSPACE`, `Cslib.Complexity.CNL`, `Cslib.Complexity.coCNL`) directly on native
`(k + 1)`-tape nondeterministic Turing machines `Turing.MultiTapeNTM (k + 1) Bool State` in the
canonical `CleanInWindow` / `IsBinaryCatalytic` catalytic-step model of `CatalyticSpace.lean`,
following [KouckyMertzPyneSami2025] (arXiv:2504.08444v1, §2, Definitions 1–4):

- On every input `a` and every binary initial catalytic tape `τ ∈ {0, 1}^{c |enc a|}`, every
  catalytic run path stays within clean window `s |enc a|` (`CleanInWindow`) and strictly binary
  catalytic invariant `IsBinaryCatalytic (c |enc a|)`, no reachable running configuration is stuck,
  every branch halts within some finite time bound `T`, every halted branch restores tape
  `Fin.last k` identically to `catalyticTape τ`, and `a ∈ A` iff some catalytic run path halts with
  output `[true]`.
- `CNSPACE` and `coCNSPACE` enforce `AdmissibleCatalystBound s c` (addressability `c n ≤ 2 ^ s n`
  and `O(s)`-space computability of `c`), matching `CSPACE`.
- Establishes the foundational inclusions `CSPACE ⊆ CNSPACE`, `CSPACE ⊆ coCNSPACE`, `CL ⊆ CNL`,
  `CL ⊆ coCNL`, `NL ⊆ CNL`, and catalyst-length monotonicity `CNSPACE_mono_catalyst`. The reverse
  collapses `CL = CNL = coCNL` are proved in
  `CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CompressOrCompute`.

## Main definitions

* `Cslib.Complexity.CatalyticStep.catalyticInitNTM`,
  `Cslib.Complexity.CatalyticStep.DecidesCatalyticallyNTM`: native nondeterministic catalytic
  decidability on `MultiTapeNTM`.
* `Cslib.Complexity.CNSPACE`, `Cslib.Complexity.coCNSPACE`,
  `Cslib.Complexity.CNL`, `Cslib.Complexity.coCNL`: nondeterministic catalytic space classes and
  complements.

## Main results

* `Cslib.Complexity.CSPACE_subset_CNSPACE`,
  `Cslib.Complexity.CSPACE_subset_coCNSPACE`: **`CSPACE(s, c) ⊆ CNSPACE(s, c)`** and
  **`CSPACE(s, c) ⊆ coCNSPACE(s, c)`**.
* `Cslib.Complexity.CL_subset_CNL`,
  `Cslib.Complexity.CL_subset_coCNL`,
  `Cslib.Complexity.NL_subset_CNL`: **`CL ⊆ CNL`**, **`CL ⊆ coCNL`**, and
  **`NL ⊆ CNL`**.
* `Cslib.Complexity.CNSPACE_mono_catalyst`: **`CNSPACE(s, c₁) ⊆ CNSPACE(O(s), c₂)`** whenever
  `c₁ ≤ c₂` and `c₂` is admissible for `s`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1–4, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Nondeterministic catalytic space (`CNSPACE`, `coCNSPACE`, `CNL`, `coCNL`) -/

/-- Initial configuration of a `(k + 1)`-tape nondeterministic machine with `k` blank clean work
tapes and tape `Fin.last k` preloaded with the binary catalytic word `τ`. -/
@[expose] def catalyticInitNTM {k : ℕ} {State : Type*} (ntm : MultiTapeNTM (k + 1) Bool State)
    (input τ : List Bool) : Cfg (k + 1) Bool State input where
  state := some ntm.q₀
  inputPos := 1
  workTapes i := if i = Fin.last k then catalyticTape τ else fun _ => none
  workTapePos _ := 0
  output := []

/-- `ntm` catalytically decides `A` (under `enc`) in clean space `s` and catalytic space `c`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1-2): for every input `a` and every
binary string `τ` of length `c a`, every run path starting at `catalyticInitNTM ntm (enc a) τ`
stays in `CleanInWindow (s a)` and `IsBinaryCatalytic (c a)`, no reachable non-halted configuration
is stuck, every branch halts within some finite time `T`, every halted branch restores tape
`Fin.last k` identically to `catalyticTape τ`, and `a ∈ A` iff some branch halts with output
`[true]`. Because `catalyticTape` marks cells outside `[0, c a)` as blank, this low-level
predicate exposes `c a` via its endmarkers; class-level uniformity is enforced by
`AdmissibleCatalystBound` in `CNSPACE`. -/
@[expose] def DecidesCatalyticallyNTM {α : Type} {k : ℕ} {State : Type*}
    (ntm : MultiTapeNTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    (∀ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ →
      ∀ cfg ∈ p, CleanInWindow (s a) cfg ∧
        IsBinaryCatalytic (c a) (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) ∧
    (∀ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ →
      ¬p.last.Halted → ∃ cfg', ntm.Step p.last cfg') ∧
    (∃ T : ℕ, ∀ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ →
      T ≤ p.time → p.last.Halted) ∧
    (∀ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ →
      p.last.Halted → p.last.workTapes (Fin.last k) = catalyticTape τ) ∧
    (a ∈ A ↔ ∃ p : ntm.RunPath (enc a), p.head = catalyticInitNTM ntm (enc a) τ ∧
      p.last.Halted ∧ p.last.output = [true])

private noncomputable def liftEmbAction {kP k : ℕ} {StateP State : Type*}
    (e : Fin (k + 2) ↪ Fin (kP + k + 2))
    (a : Action (k + 2) Bool (State ⊕ (State × BinCounterPhase))) :
    Action (kP + k + 2) Bool (StateP ⊕ (State ⊕ (State × BinCounterPhase))) :=
  ⟨a.inputTape, fun i => match partialInv e i with | none => (none, 0) | some j => a.workTapes j,
    a.output, a.state.map .inr⟩

private abbrev liftP1 {kP k : ℕ} {StateP State : Type*} {w : List Bool}
    (e : Fin (k + 2) ↪ Fin (kP + k + 2))
    (g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w)
    (tapes : Fin (kP + k + 2) → ℤ → Option Bool) (heads : Fin (kP + k + 2) → ℤ) :
    Cfg (kP + k + 2) Bool (StateP ⊕ (State ⊕ (State × BinCounterPhase))) w :=
  Cfg.mapState (Option.map (Sum.inr (α := StateP))) (embed e g tapes heads)

@[local simp] private lemma liftP1_state {kP k : ℕ} {StateP State : Type*} {w : List Bool}
    (e : Fin (k + 2) ↪ Fin (kP + k + 2))
    (g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w)
    (tapes : Fin (kP + k + 2) → ℤ → Option Bool) (heads : Fin (kP + k + 2) → ℤ) :
    (liftP1 (StateP := StateP) e g tapes heads).state = g.state.map .inr := rfl

@[local simp] private lemma liftP1_halted {kP k : ℕ} {StateP State : Type*} {w : List Bool}
    (e : Fin (k + 2) ↪ Fin (kP + k + 2))
    (g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w)
    (tapes : Fin (kP + k + 2) → ℤ → Option Bool) (heads : Fin (kP + k + 2) → ℤ) :
    (liftP1 (StateP := StateP) e g tapes heads).Halted ↔ g.Halted := by
  simp [Cfg.Halted]

@[local simp] private lemma liftP1_output {kP k : ℕ} {StateP State : Type*} {w : List Bool}
    (e : Fin (k + 2) ↪ Fin (kP + k + 2))
    (g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w)
    (tapes : Fin (kP + k + 2) → ℤ → Option Bool) (heads : Fin (kP + k + 2) → ℤ) :
    (liftP1 (StateP := StateP) e g tapes heads).output = g.output := rfl

@[local simp] private lemma liftP1_workTapeSymbols {kP k : ℕ} {StateP State : Type*} {w : List Bool}
    (e : Fin (k + 2) ↪ Fin (kP + k + 2))
    (g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w)
    (tapes : Fin (kP + k + 2) → ℤ → Option Bool) (heads : Fin (kP + k + 2) → ℤ)
    (j : Fin (k + 2)) :
    (liftP1 (StateP := StateP) e g tapes heads).workTapeSymbols (e j) = g.workTapeSymbols j := by
  simp [liftP1, Cfg.workTapeSymbols, Cfg.mapState, embed_workTapes_embed, embed_workTapePos_embed]

@[local simp] private lemma liftP1_inp {kP k : ℕ} {StateP State : Type*} {w : List Bool}
    (e : Fin (k + 2) ↪ Fin (kP + k + 2))
    (g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w)
    (tapes : Fin (kP + k + 2) → ℤ → Option Bool) (heads : Fin (kP + k + 2) → ℤ) :
    (liftP1 (StateP := StateP) e g tapes heads).inputSymbol = g.inputSymbol := rfl

@[local simp] private lemma liftEmbAction_apply {kP k : ℕ} {StateP State : Type*} {w : List Bool}
    (e : Fin (k + 2) ↪ Fin (kP + k + 2))
    (a : Action (k + 2) Bool (State ⊕ (State × BinCounterPhase)))
    (g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w)
    (tapes : Fin (kP + k + 2) → ℤ → Option Bool) (heads : Fin (kP + k + 2) → ℤ) :
    (liftEmbAction (StateP := StateP) e a).apply (liftP1 e g tapes heads) =
      liftP1 e (a.apply g) tapes heads := by
  refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
  · simp only [Action.apply, liftEmbAction, liftP1, Cfg.mapState, embed]
    cases partialInv e i <;> rfl
  · simp only [Action.apply, liftEmbAction, liftP1, Cfg.mapState, embed]
    cases partialInv e i <;> simp

private noncomputable def seqGateNTM {kP k : ℕ} {StateP State : Type*}
    (tm₀ : MultiTapeTM (kP + k + 2) Bool StateP) (emb : Fin (k + 2) ↪ Fin (kP + k + 2))
    (ntm : MultiTapeNTM (k + 1) Bool State) :
    MultiTapeNTM (kP + k + 2) Bool (StateP ⊕ (State ⊕ (State × BinCounterPhase))) where
  q₀ := .inl tm₀.q₀
  Tr st inp work act :=
    match st with
    | .inl p =>
      let a := tm₀.tr p inp work
      act = ⟨a.inputTape, a.workTapes, a.output,
        match a.state with | none => some (.inr (.inl ntm.q₀)) | some p' => some (.inl p')⟩
    | .inr (.inl q) =>
      let isEnd := (work (emb (Fin.last k).castSucc)).isNone
      let virt : Fin (k + 1) → Option Bool :=
        Fin.lastCases (if isEnd then none else work (emb (Fin.last (k + 1))))
          fun j => work (emb j.castSucc.castSucc)
      ∃ a, ntm.Tr q inp virt a ∧ act = liftEmbAction emb (gateAction isEnd a)
    | .inr (.inr (q, ph)) =>
      act = liftEmbAction emb (gateCounterAction q ph (work (emb (Fin.last k).castSucc)))

private def SeqGateCounter {k : ℕ} {State : Type*} {w : List Bool}
    (s c₁ : ℕ) (τ₂ : List Bool) (v : Cfg (k + 1) Bool State w)
    (g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w) (u r : ℕ) : Prop :=
  ∃ (q' : State) (pc : ℤ → Option Bool) (rem : ℕ) (ph₀ : BinCounterPhase),
    v.state = some q' ∧ r < u ∧ u ≤ 2 * s + 9 ∧
    (∀ z, pc z = if z < c₁ then v.workTapes (Fin.last k) z else catalyticTape τ₂ z) ∧
    binCounterStep^[u] (some ph₀, tapeOfList (encNat rem), 0) =
      (none, tapeOfList (encNat ((c₁ : ℤ) - v.workTapePos (Fin.last k)).toNat), 0) ∧
    (∀ t ≤ u, (binCounterStep^[t] (some ph₀, tapeOfList (encNat rem), 0)).2.2.natAbs ≤ s + 4 ∧
      (t < u → (binCounterStep^[t] (some ph₀, tapeOfList (encNat rem), 0)).1.isSome)) ∧
    let (st', tape', pos') := binCounterStep^[r] (some ph₀, tapeOfList (encNat rem), 0)
    g = ⟨some (st'.elim (.inl q') fun ph' => .inr (q', ph')),
      v.inputPos, Fin.lastCases pc (Fin.lastCases tape' fun j => v.workTapes j.castSucc),
      Fin.lastCases (v.workTapePos (Fin.last k))
        (Fin.lastCases pos' fun j => v.workTapePos j.castSucc), v.output⟩

private def SeqGateInv {kP k : ℕ} {StateP State : Type*} {w : List Bool}
    (tm₀ : MultiTapeTM (kP + k + 2) Bool StateP) (emb : Fin (k + 2) ↪ Fin (kP + k + 2))
    (ntm : MultiTapeNTM (k + 1) Bool State) (s c₁ t₀ : ℕ) (τ₂ : List Bool)
    (n : ℕ) (cfg : Cfg (kP + k + 2) Bool (StateP ⊕ (State ⊕ (State × BinCounterPhase))) w) : Prop :=
  (n < t₀ ∧ cfg = (tm₀.step^[n] (catalyticInit tm₀ w τ₂)).mapState (Option.map .inl)) ∨
  (t₀ ≤ n ∧ ∃ g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w,
    let mid := tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)
    cfg = liftP1 emb g mid.workTapes mid.workTapePos ∧
    ∃ vp : ntm.RunPath w, vp.head = catalyticInitNTM ntm w (τ₂.take c₁) ∧
      ((GateCouple c₁ τ₂ vp.last g ∧ (¬ g.Halted → n - t₀ ≤ vp.length * (2 * s + 10))) ∨
        ∃ u r, SeqGateCounter s c₁ τ₂ vp.last g u r ∧
          (n - t₀) + (u - r) ≤ vp.length * (2 * s + 10)))

private noncomputable abbrev phase0Cfg {kP k : ℕ} {StateP State : Type*} {w : List Bool}
    (tm₀ : MultiTapeTM (kP + k + 2) Bool StateP) (emb : Fin (k + 2) ↪ Fin (kP + k + 2))
    (ntm : MultiTapeNTM (k + 1) Bool State) (τ₂ : List Bool) (t₀ m : ℕ) :
    Cfg (kP + k + 2) Bool (StateP ⊕ (State ⊕ (State × BinCounterPhase))) w :=
  if m < t₀ then (tm₀.step^[m] (catalyticInit tm₀ w τ₂)).mapState (Option.map .inl)
  else let mid := tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)
    liftP1 emb (viewCfg emb (mid.withState (some (.inl ntm.q₀)))) mid.workTapes mid.workTapePos

private lemma seqGateNTM_phase0_step {kP k : ℕ} {StateP State : Type*} {w τ₂ : List Bool}
    {tm₀ : MultiTapeTM (kP + k + 2) Bool StateP} {emb : Fin (k + 2) ↪ Fin (kP + k + 2)}
    {ntm : MultiTapeNTM (k + 1) Bool State} {t₀ n : ℕ}
    (hn : n < t₀) (hhalt0 : (tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).Halted)
    (hrun0 : ∀ m < t₀, (tm₀.step^[m] (catalyticInit tm₀ w τ₂)).state.isSome) :
    ∀ cfg', (seqGateNTM tm₀ emb ntm).Step
      ((tm₀.step^[n] (catalyticInit tm₀ w τ₂)).mapState (Option.map .inl)) cfg' ↔
      cfg' = phase0Cfg tm₀ emb ntm τ₂ t₀ (n + 1) := by
  intro cfg'
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hrun0 n hn)
  set cₙ := tm₀.step^[n] (catalyticInit tm₀ w τ₂)
  have hst : tm₀.step cₙ = (tm₀.tr p cₙ.inputSymbol cₙ.workTapeSymbols).apply cₙ := step_of_state hp
  have hst1 : (cₙ.mapState (Option.map Sum.inl)).state =
      some (Sum.inl (β := State ⊕ (State × BinCounterPhase)) p) := by simp [Cfg.mapState, hp]
  simp only [MultiTapeNTM.Step, hst1, seqGateNTM, exists_eq_left]
  apply iff_of_eq
  refine congrArg (cfg' = ·) ?_
  have hms_i : (cₙ.mapState (Option.map
      (Sum.inl (β := State ⊕ (State × BinCounterPhase))))).inputSymbol = cₙ.inputSymbol := rfl
  have hms_w : (cₙ.mapState (Option.map
      (Sum.inl (β := State ⊕ (State × BinCounterPhase))))).workTapeSymbols =
        cₙ.workTapeSymbols := rfl
  rw [hms_i, hms_w]
  dsimp only [phase0Cfg]
  split_ifs with hlt
  · obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp (hrun0 (n + 1) hlt)
    rw [Function.iterate_succ_apply', hst] at hp' ⊢
    have htr : (tm₀.tr p cₙ.inputSymbol cₙ.workTapeSymbols).state = some p' := by
      simpa [Action.apply] using hp'
    exact Cfg.ext (by simp [Action.apply, Cfg.mapState, htr]) rfl rfl rfl rfl
  · obtain rfl : n + 1 = t₀ := by omega
    rw [Function.iterate_succ_apply', hst] at hhalt0 ⊢
    have hnone : (tm₀.tr p cₙ.inputSymbol cₙ.workTapeSymbols).state = none := by
      simpa [Action.apply, Cfg.Halted] using hhalt0
    refine Eq.trans ?_ (congrArg (Cfg.mapState (Option.map Sum.inr)) (embed_viewCfg emb
      (((tm₀.tr p cₙ.inputSymbol cₙ.workTapeSymbols).apply cₙ).withState
        (some (Sum.inl (β := State × BinCounterPhase) ntm.q₀))))).symm
    exact Cfg.ext (by simp [Action.apply, Cfg.mapState, hnone]) rfl rfl rfl rfl

private lemma seqGate_action_branches {k : ℕ} {State : Type*} {w τ₂ : List Bool} {s c₁ : ℕ}
    {v : Cfg (k + 1) Bool State w} {g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w}
    (hq : v.state.isSome) (haddr : c₁ ≤ 2 ^ s)
    (hbin : IsBinaryCatalytic c₁ (v.workTapes (Fin.last k)) (v.workTapePos (Fin.last k)))
    (a : Action (k + 1) Bool State) (hcp : GateCouple c₁ τ₂ v g) :
    let isEnd := (g.workTapeSymbols (Fin.last k).castSucc).isNone
    GateCouple c₁ τ₂ (a.apply v) ((gateAction isEnd a).apply g) ∨
      ∃ u, u ≤ 2 * s + 9 ∧
        SeqGateCounter s c₁ τ₂ (a.apply v) ((gateAction isEnd a).apply g) u 0 := by
  obtain ⟨_, pc', hpc', hg1⟩ := gateCouple_apply_action hq hbin hcp a
  set rem := ((c₁ : ℤ) - v.workTapePos (Fin.last k)).toNat
  by_cases h1 : a.state = none ∨ (a.workTapes (Fin.last k)).2 = 0
  · refine .inl ⟨pc', tapeOfList (encNat rem), hpc', fun hs => ?_, ?_⟩
    · rcases h1 with hst | hmv
      · simp [Action.apply, hst] at hs
      · simp [Action.apply, hmv, rem]
    · rw [hg1]
      rcases h1 with hst | hmv <;> cases ha : a.state <;> simp_all [gateAction, Action.apply]
  · push Not at h1
    obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.mp h1.1
    have hremLen : (encNat rem).length ≤ s + 2 := encNat_rem_length_le haddr hbin.1
    obtain ⟨u, hu1, hub, hend, hpre⟩ := binCounter_run (rem := rem) h1.2
    have hstA : (gateAction (g.workTapeSymbols (Fin.last k).castSucc).isNone a).state =
        some (.inr (q', if (a.workTapes (Fin.last k)).2 = -1 then .incCarry else .decBorrow)) := by
      cases hmv : (a.workTapes (Fin.last k)).2 <;> simp_all [gateAction]
    let ph₀ := if (a.workTapes (Fin.last k)).2 = -1 then BinCounterPhase.incCarry else .decBorrow
    have hrem' : ((c₁ : ℤ) - (a.apply v).workTapePos (Fin.last k)).toNat =
        ((rem : ℤ) - (a.workTapes (Fin.last k)).2).toNat := by
      rw [show (a.apply v).workTapePos (Fin.last k) = v.workTapePos (Fin.last k) +
        (a.workTapes (Fin.last k)).2 from rfl, Int.toNat_of_nonneg (sub_nonneg.mpr hbin.2.1)]
      simp [sub_add_eq_sub_sub]
    exact .inr ⟨u, by omega, q', pc', rem, ph₀, by simpa [Action.apply] using hq', by omega,
      by omega, hpc', by simpa only [hrem'] using hend,
      fun t ht => ⟨(hpre t ht).1.trans (by omega), (hpre t ht).2⟩, by simp [hg1, hstA, ph₀]⟩

private lemma seqGateNTM_step_coupled {kP k : ℕ} {StateP State : Type*} {w τ₂ : List Bool}
    {tm₀ : MultiTapeTM (kP + k + 2) Bool StateP} {emb : Fin (k + 2) ↪ Fin (kP + k + 2)}
    {ntm : MultiTapeNTM (k + 1) Bool State} {c₁ : ℕ} {q : State}
    {v : Cfg (k + 1) Bool State w} {g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w}
    {tapes : Fin (kP + k + 2) → ℤ → Option Bool} {heads : Fin (kP + k + 2) → ℤ}
    (hq : v.state = some q)
    (hbin : IsBinaryCatalytic c₁ (v.workTapes (Fin.last k)) (v.workTapePos (Fin.last k)))
    (hcp : GateCouple c₁ τ₂ v g) (cfg' : Cfg (kP + k + 2) Bool _ w) :
    (seqGateNTM tm₀ emb ntm).Step (liftP1 emb g tapes heads) cfg' ↔
      ∃ a, ntm.Tr q v.inputSymbol v.workTapeSymbols a ∧
        cfg' = liftP1 emb ((gateAction (g.workTapeSymbols (Fin.last k).castSucc).isNone a).apply g)
          tapes heads := by
  have ⟨_, _, _, _, hgEq⟩ := hcp
  have hgst : g.state = some (.inl q) := by simp [hgEq, hq]
  have hinp : g.inputSymbol = v.inputSymbol := by simp [Cfg.inputSymbol, hgEq]
  have hvirt :=
    (gateCouple_apply_action (by simp [hq]) hbin hcp ⟨0, fun _ => (none, 0), none, none⟩).1
  simp only [MultiTapeNTM.Step, liftP1_state, hgst, Option.map_some, seqGateNTM,
    liftP1_workTapeSymbols, liftP1_inp, hinp, hvirt]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by simp⟩

private lemma seqGateNTM_step_counter {kP k : ℕ} {StateP State : Type*} {w τ₂ : List Bool}
    (tm₀ : MultiTapeTM (kP + k + 2) Bool StateP) (emb : Fin (k + 2) ↪ Fin (kP + k + 2))
    (ntm : MultiTapeNTM (k + 1) Bool State) {s c₁ u r : ℕ}
    {v : Cfg (k + 1) Bool State w} {g : Cfg (k + 2) Bool (State ⊕ (State × BinCounterPhase)) w}
    (tapes : Fin (kP + k + 2) → ℤ → Option Bool) (heads : Fin (kP + k + 2) → ℤ)
    (hcnt : SeqGateCounter s c₁ τ₂ v g u r) :
    ∃ g', (∀ cfg', (seqGateNTM tm₀ emb ntm).Step (liftP1 emb g tapes heads) cfg' ↔
        cfg' = liftP1 emb g' tapes heads) ∧
      ((r + 1 < u ∧ SeqGateCounter s c₁ τ₂ v g' u (r + 1)) ∨
        (r + 1 = u ∧ GateCouple c₁ τ₂ v g')) := by
  obtain ⟨q', pc, rem, ph₀, hq', hru, huB, hpc, hend, hpre, hgEq⟩ := hcnt
  obtain ⟨ph', hph'⟩ := Option.isSome_iff_exists.mp ((hpre r hru.le).2 hru)
  rcases hres : binCounterStep^[r] (some ph₀, tapeOfList (encNat rem), 0) with ⟨r1, r2, r3⟩
  obtain rfl : r1 = some ph' := by
    rw [hres] at hph'
    exact hph'
  have hgEq' : g = ⟨some (.inr (q', ph')), v.inputPos,
      Fin.lastCases pc (Fin.lastCases r2 fun j => v.workTapes j.castSucc),
      Fin.lastCases (v.workTapePos (Fin.last k))
        (Fin.lastCases r3 fun j => v.workTapePos j.castSucc), v.output⟩ := by
    rw [hres] at hgEq
    exact hgEq
  have hgst : g.state = some (.inr (q', ph')) := by simp [hgEq']
  have hsym : g.workTapeSymbols (Fin.last k).castSucc = r2 r3 := by
    simp [hgEq', Cfg.workTapeSymbols]
  refine ⟨(gateCounterAction q' ph' (r2 r3)).apply g, fun cfg' => ?_, ?_⟩
  · simp [MultiTapeNTM.Step, hgst, hsym, seqGateNTM]
  · rw [hgEq', gateCounterAction_apply, show binCounterStep (some ph', r2, r3) =
      binCounterStep^[r + 1] (some ph₀, tapeOfList (encNat rem), 0) by
        rw [Function.iterate_succ_apply', hres]]
    by_cases hlt : r + 1 < u
    · exact .inl ⟨hlt, q', pc, rem, ph₀, hq', hlt, huB, hpc, hend, hpre, rfl⟩
    · obtain rfl : r + 1 = u := by omega
      rw [hend]
      exact .inr ⟨rfl, pc, tapeOfList (encNat ((c₁ : ℤ) - v.workTapePos (Fin.last k)).toNat),
        hpc, fun _ => rfl, by simp [hq']⟩

private lemma seqGateNTM_inv_runPath {kP k : ℕ} {StateP State : Type*} {w τ₂ : List Bool}
    {tm₀ : MultiTapeTM (kP + k + 2) Bool StateP} {emb : Fin (k + 2) ↪ Fin (kP + k + 2)}
    {ntm : MultiTapeNTM (k + 1) Bool State} {s c₁ t₀ : ℕ} (haddr : c₁ ≤ 2 ^ s)
    (hhalt0 : (tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).Halted)
    (hrun0 : ∀ m < t₀, (tm₀.step^[m] (catalyticInit tm₀ w τ₂)).state.isSome)
    (hcp0 : GateCouple c₁ τ₂ (catalyticInitNTM ntm w (τ₂.take c₁))
      (viewCfg emb ((tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).withState (some (.inl ntm.q₀)))))
    (hbinAll : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w (τ₂.take c₁) →
      ∀ cfg ∈ p, IsBinaryCatalytic c₁ (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (p : (seqGateNTM tm₀ emb ntm).RunPath w)
    (hp : p.head = catalyticInitNTM (seqGateNTM tm₀ emb ntm) w τ₂) :
    SeqGateInv tm₀ emb ntm s c₁ t₀ τ₂ p.length p.last := by
  induction p using RelSeries.inductionOn' with
  | singleton c => exact .inl ⟨Nat.pos_of_ne_zero fun h0 => Option.some_ne_none _ (h0 ▸ hhalt0), hp⟩
  | snoc p c hc ih =>
    simp only [RelSeries.last_snoc, RelSeries.snoc_length]
    rcases ih (by simpa using hp) with
      ⟨hn, hEq⟩ | ⟨htn, g, hEq, vp, hvp, ⟨hcp, hnt⟩ | ⟨u, r, hcnt, hnt⟩⟩
    · have hc' := (seqGateNTM_phase0_step hn hhalt0 hrun0 c).mp (hEq ▸ hc)
      dsimp only [phase0Cfg] at hc'
      split_ifs at hc' with hlt
      · exact .inl ⟨hlt, hc'⟩
      · exact .inr ⟨by omega, _, hc', .singleton _ _, rfl, .inl ⟨hcp0, fun _ => by omega⟩⟩
    · cases hq : vp.last.state with
      | none => exact .inr ⟨by omega, g, (MultiTapeNTM.step_of_halt ((liftP1_halted ..).mpr
          (hcp.halted_and_output.1.mpr hq))).mp (hEq ▸ hc), vp, hvp,
          .inl ⟨hcp, fun h => absurd (hcp.halted_and_output.1.mpr hq) h⟩⟩
      | some q =>
        have hbin := hbinAll vp hvp vp.last vp.last_mem
        obtain ⟨a, haTr, rfl⟩ := (seqGateNTM_step_coupled hq hbin hcp c).mp (hEq ▸ hc)
        let vp' := vp.snoc (a.apply vp.last) (by simpa [MultiTapeNTM.Step, hq] using ⟨a, haTr, rfl⟩)
        have hlen : vp'.length = vp.length + 1 := RelSeries.snoc_length ..
        have h0 := hnt (mt hcp.halted_and_output.1.mp (by simp [Cfg.Halted, hq]))
        have hsub := Nat.sub_add_comm (m := 1) htn
        exact .inr ⟨by omega, _, rfl, vp', by simpa [vp'] using hvp,
          (seqGate_action_branches (by simp [hq]) haddr hbin a hcp).elim
            (fun h => .inl ⟨by simpa [vp'] using h, fun _ => by nlinarith⟩)
            fun ⟨u, hb, h⟩ => .inr ⟨u, 0, by simpa [vp'] using h, by nlinarith [Nat.sub_zero u]⟩⟩
    · exact let ⟨g', hst, hnext⟩ := seqGateNTM_step_counter tm₀ emb ntm _ _ hcnt
      .inr ⟨by omega, g', (hst c).mp (hEq ▸ hc), vp, hvp, hnext.elim
        (fun ⟨_, h⟩ => .inr ⟨u, r + 1, h, by omega⟩) fun ⟨_, h⟩ => .inl ⟨h, fun _ => by omega⟩⟩

private lemma seqGateNTM_inv_halted {kP k : ℕ} {StateP State : Type*} {w τ₂ : List Bool}
    {tm₀ : MultiTapeTM (kP + k + 2) Bool StateP} {emb : Fin (k + 2) ↪ Fin (kP + k + 2)}
    {ntm : MultiTapeNTM (k + 1) Bool State} {s c₁ t₀ n : ℕ}
    (hrun0 : ∀ m < t₀, (tm₀.step^[m] (catalyticInit tm₀ w τ₂)).state.isSome)
    {cfg : Cfg (kP + k + 2) Bool _ w} (hinv : SeqGateInv tm₀ emb ntm s c₁ t₀ τ₂ n cfg)
    (hH : cfg.Halted) :
    ∃ vp : ntm.RunPath w, vp.head = catalyticInitNTM ntm w (τ₂.take c₁) ∧ vp.last.Halted ∧
      cfg.output = vp.last.output ∧
      (∀ z, cfg.workTapes (emb (Fin.last (k + 1))) z =
        if z < c₁ then vp.last.workTapes (Fin.last k) z else catalyticTape τ₂ z) := by
  rcases hinv with ⟨hn, rfl⟩ | ⟨_, g, rfl, vp, hvp, ⟨⟨_, _, hpc, _, hgEq⟩, _⟩ | ⟨_, _, hcnt, _⟩⟩
  · exact absurd (by simpa [Cfg.Halted, Cfg.mapState] using hH)
      (Option.isSome_iff_ne_none.mp (hrun0 n hn))
  · exact ⟨vp, hvp, by simpa [hgEq, Cfg.Halted] using hH, by simp [hgEq], fun z => by
      simpa [liftP1, Cfg.mapState, embed_workTapes_embed, hgEq] using hpc z⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hgEq⟩ := hcnt
    simp [Cfg.Halted, hgEq] at hH

private lemma seqGateNTM_inv_nonstuck {kP k : ℕ} {StateP State : Type*} {w τ₂ : List Bool}
    {tm₀ : MultiTapeTM (kP + k + 2) Bool StateP} {emb : Fin (k + 2) ↪ Fin (kP + k + 2)}
    {ntm : MultiTapeNTM (k + 1) Bool State} {s c₁ t₀ n : ℕ}
    (hhalt0 : (tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).Halted)
    (hrun0 : ∀ m < t₀, (tm₀.step^[m] (catalyticInit tm₀ w τ₂)).state.isSome)
    (hbinAll : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w (τ₂.take c₁) →
      ∀ cfg ∈ p, IsBinaryCatalytic c₁ (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hns : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w (τ₂.take c₁) →
      ¬ p.last.Halted → ∃ cfg', ntm.Step p.last cfg')
    {cfg : Cfg (kP + k + 2) Bool _ w} (hinv : SeqGateInv tm₀ emb ntm s c₁ t₀ τ₂ n cfg)
    (hnH : ¬ cfg.Halted) : ∃ cfg', (seqGateNTM tm₀ emb ntm).Step cfg cfg' := by
  rcases hinv with ⟨hn, rfl⟩ | ⟨_, _, rfl, vp, hvp, ⟨hcp, _⟩ | ⟨_, _, hcnt, _⟩⟩
  · exact ⟨_, (seqGateNTM_phase0_step hn hhalt0 hrun0 _).mpr rfl⟩
  · obtain ⟨q, hq⟩ :=
      Option.ne_none_iff_exists'.mp (mt hcp.halted_and_output.1.mpr (by simpa using hnH))
    obtain ⟨_, a, hT, _⟩ : ∃ c a, ntm.Tr q _ _ a ∧ c = a.apply vp.last :=
      by simpa only [MultiTapeNTM.Step, hq] using hns vp hvp (by simp [Cfg.Halted, hq])
    exact ⟨_, (seqGateNTM_step_coupled hq (hbinAll vp hvp _ vp.last_mem) hcp _).mpr ⟨a, hT, rfl⟩⟩
  · exact (seqGateNTM_step_counter tm₀ emb ntm _ _ hcnt).elim fun _ h => ⟨_, (h.1 _).mpr rfl⟩

private lemma seqGateNTM_phase0_path {kP k : ℕ} {StateP State : Type*} {w τ₂ : List Bool}
    (tm₀ : MultiTapeTM (kP + k + 2) Bool StateP) (emb : Fin (k + 2) ↪ Fin (kP + k + 2))
    (ntm : MultiTapeNTM (k + 1) Bool State) {t₀ : ℕ}
    (hhalt0 : (tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).Halted)
    (hrun0 : ∀ m < t₀, (tm₀.step^[m] (catalyticInit tm₀ w τ₂)).state.isSome) :
    let mid := tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)
    ∃ p₀ : (seqGateNTM tm₀ emb ntm).RunPath w,
      p₀.head = catalyticInitNTM (seqGateNTM tm₀ emb ntm) w τ₂ ∧
      p₀.last = liftP1 emb (viewCfg emb (mid.withState (some (.inl ntm.q₀))))
        mid.workTapes mid.workTapePos :=
  ⟨⟨t₀, fun i => phase0Cfg tm₀ emb ntm τ₂ t₀ i.val, fun i => show (seqGateNTM tm₀ emb ntm).Step _ _
      from by simpa only [Fin.val_castSucc, Fin.val_succ, phase0Cfg, i.isLt, ↓reduceIte] using
        ((seqGateNTM_phase0_step i.isLt hhalt0 hrun0 _).mpr rfl)⟩,
    by simp [RelSeries.head, phase0Cfg, Nat.pos_of_ne_zero fun (h0 : t₀ = 0) =>
      Option.some_ne_none _ (h0 ▸ hhalt0), catalyticInit, catalyticInitNTM, seqGateNTM,
      Cfg.mapState], by simp [RelSeries.last, phase0Cfg]⟩

private lemma seqGateNTM_counter_path {kP k : ℕ} {StateP State : Type*} {w τ₂ : List Bool}
    (tm₀ : MultiTapeTM (kP + k + 2) Bool StateP) (emb : Fin (k + 2) ↪ Fin (kP + k + 2))
    (ntm : MultiTapeNTM (k + 1) Bool State) {s c₁ u : ℕ}
    (tapes : Fin (kP + k + 2) → ℤ → Option Bool) (heads : Fin (kP + k + 2) → ℤ)
    {v' : Cfg (k + 1) Bool State w} :
    ∀ d, ∀ {r g}, u - r = d → SeqGateCounter s c₁ τ₂ v' g u r →
      ∃ pcnt : (seqGateNTM tm₀ emb ntm).RunPath w,
        pcnt.head = liftP1 emb g tapes heads ∧
        ∃ g', pcnt.last = liftP1 emb g' tapes heads ∧ GateCouple c₁ τ₂ v' g'
  | 0, _, _, hd, ⟨_, _, _, _, _, hru, _, _, _, _, _⟩ => by omega
  | d + 1, _, _, hd, hcnt => by
    obtain ⟨g', hst, ⟨_, hcnt'⟩ | ⟨_, hcp'⟩⟩ := seqGateNTM_step_counter tm₀ emb ntm tapes heads hcnt
    · obtain ⟨pc, hH, g'', hL, hcp''⟩ :=
        seqGateNTM_counter_path tm₀ emb ntm tapes heads d (by omega) hcnt'
      exact ⟨pc.cons _ (hH ▸ (hst _).mpr rfl), rfl, g'', by simpa using hL, hcp''⟩
    · exact ⟨(RelSeries.singleton _ _).snoc _ ((hst _).mpr rfl), rfl, g', rfl, hcp'⟩

private lemma seqGateNTM_forward {kP k : ℕ} {StateP State : Type*} {w τ₂ : List Bool}
    {tm₀ : MultiTapeTM (kP + k + 2) Bool StateP} {emb : Fin (k + 2) ↪ Fin (kP + k + 2)}
    {ntm : MultiTapeNTM (k + 1) Bool State} {s c₁ t₀ : ℕ} (haddr : c₁ ≤ 2 ^ s)
    (hhalt0 : (tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).Halted)
    (hrun0 : ∀ m < t₀, (tm₀.step^[m] (catalyticInit tm₀ w τ₂)).state.isSome)
    (hcp0 : GateCouple c₁ τ₂ (catalyticInitNTM ntm w (τ₂.take c₁))
      (viewCfg emb ((tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).withState (some (.inl ntm.q₀)))))
    (hbinAll : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w (τ₂.take c₁) →
      ∀ cfg ∈ p, IsBinaryCatalytic c₁ (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (vp : ntm.RunPath w) (hvp : vp.head = catalyticInitNTM ntm w (τ₂.take c₁)) :
    ∃ p : (seqGateNTM tm₀ emb ntm).RunPath w,
      p.head = catalyticInitNTM (seqGateNTM tm₀ emb ntm) w τ₂ ∧
      ∃ g, p.last = liftP1 emb g (tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).workTapes
        (tm₀.step^[t₀] (catalyticInit tm₀ w τ₂)).workTapePos ∧ GateCouple c₁ τ₂ vp.last g := by
  induction vp using RelSeries.inductionOn' with
  | singleton c => exact let ⟨p₀, hp0H, hp0L⟩ := seqGateNTM_phase0_path tm₀ emb ntm hhalt0 hrun0
    ⟨p₀, hp0H, _, hp0L, (show c = catalyticInitNTM ntm w (τ₂.take c₁) from hvp) ▸ hcp0⟩
  | snoc vp v' hstep ih =>
    obtain ⟨p, hpH, g, hpL, hcp⟩ := ih (by simpa using hvp)
    cases hq : vp.last.state with
    | none => exact ⟨p, hpH, g, hpL, by simpa [(MultiTapeNTM.step_of_halt hq).mp hstep] using hcp⟩
    | some q =>
      obtain ⟨a, haTr, rfl⟩ : ∃ a, ntm.Tr q _ _ a ∧ v' = a.apply vp.last :=
        by simpa only [MultiTapeNTM.Step, hq] using show ntm.Step vp.last v' from hstep
      have hbin := hbinAll vp (by simpa using hvp) vp.last vp.last_mem
      have hs1 := hpL ▸ (seqGateNTM_step_coupled (tm₀ := tm₀) hq hbin hcp _).mpr ⟨a, haTr, rfl⟩
      exact (seqGate_action_branches (by simp [hq]) haddr hbin a hcp).elim
        (fun h => ⟨p.snoc _ hs1, by simpa using hpH, _, RelSeries.last_snoc .., by simpa using h⟩)
        fun ⟨u, _, hcnt⟩ => (seqGateNTM_counter_path tm₀ emb ntm _ _ u rfl hcnt).elim fun pc h =>
          ⟨(p.snoc _ hs1).smash pc (by simpa using h.1.symm), by simpa using hpH, h.2.choose,
            (RelSeries.last_smash ..).trans h.2.choose_spec.1, by simpa using h.2.choose_spec.2⟩

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open CatalyticStep _root_.Turing _root_.Turing.MultiTapeTM

/-- Nondeterministic catalytic space class `CNSPACE(s, c)` with `AdmissibleCatalystBound s c`
(`c ≤ 2^s` and `O(s)`-space computability of `c`,
[KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1-3). -/
@[expose] def CNSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | AdmissibleCatalystBound s c ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM (k + 1) Bool State),
      DecidesCatalyticallyNTM ntm enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- Complement of `CNSPACE(s, c)` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2,
Definition 3). -/
@[expose] def coCNSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | Aᶜ ∈ CNSPACE enc s c}

/-- **`CNL`**: nondeterministic catalytic logarithmic space, `CNSPACE(O(log n), poly(n))`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 4). -/
@[expose] def CNL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CNSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

/-- **`coCNL`**: complements of languages in `CNL`, `coCNSPACE(O(log n), poly(n))`
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 4). -/
@[expose] def coCNL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ coCNSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

-- Addressability boundary check: violating `c ≤ 2 ^ s` leaves `CNSPACE` empty.
private example {α : Type} {enc : α ↪ List Bool} :
    CNSPACE enc (fun _ => 0) (fun _ => 2) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
    have : 2 ≤ 2 ^ 0 := h.1.addr 0
    omega

/-! ### Foundational inclusions (`CSPACE ⊆ CNSPACE`, `CSPACE ⊆ coCNSPACE`, `CL ⊆ CNL`) -/

/-- **`CSPACE ⊆ CNSPACE`**: every deterministic catalytic decider is a nondeterministic catalytic
decider. -/
theorem CSPACE_subset_CNSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    CSPACE enc s c ⊆ CNSPACE enc s c := by
  classical
  rintro A ⟨haddr, k, State, hFin, tm, hdec⟩
  refine ⟨haddr, k, State, hFin, tm.toMultiTapeNTM, fun a τ hlen => ?_⟩
  obtain ⟨hclean, hcat, T, hhalt, hrest, hout⟩ := hdec a τ hlen
  have hinit : catalyticInitNTM tm.toMultiTapeNTM (enc a) τ = catalyticInit tm (enc a) τ := rfl
  have hlast_eq : ∀ rp : tm.toMultiTapeNTM.RunPath (enc a),
      rp.head = catalyticInitNTM tm.toMultiTapeNTM (enc a) τ → rp.last.Halted →
      rp.last = tm.step^[T] (catalyticInit tm (enc a) τ) := by
    intro rp hrp hH
    have hlast : rp.last = tm.runFrom (catalyticInit tm (enc a) τ) rp.length := by
      simpa [hrp, hinit] using tm.runPath_last_eq_runFrom rp
    rcases le_total rp.length T with hle | hge
    · rw [hlast, ← tm.runFrom_eq_of_halt _ hle (hlast ▸ hH)]
      rfl
    · rw [hlast, tm.runFrom_eq_of_halt _ hge hhalt]
      rfl
  refine ⟨?_, fun rp _ _ => ⟨tm.step rp.last, MultiTapeTM.step_iff.mpr rfl⟩, ?_, ?_, ?_⟩
  · intro rp hrp cfg hcfg
    obtain ⟨i, rfl⟩ := hcfg
    rw [tm.runPath_apply_eq_runFrom rp i, hrp, hinit]
    exact ⟨hclean i.val, hcat i.val⟩
  · refine ⟨T, fun rp hrp htime => ?_⟩
    have hlast : rp.last = tm.runFrom (catalyticInit tm (enc a) τ) rp.length := by
      simpa [hrp, hinit] using tm.runPath_last_eq_runFrom rp
    change rp.last.state = none
    rw [hlast, tm.runFrom_eq_of_halt _ (show T ≤ rp.length from htime) hhalt]
    exact hhalt
  · intro rp hrp hlastH
    rw [hlast_eq rp hrp hlastH, hrest]
  · constructor
    · intro ha
      refine ⟨MultiTapeNTM.RunPath.ofDeterministic tm (catalyticInit tm (enc a) τ) T, rfl, ?_, ?_⟩
      · simpa [MultiTapeTM.runFrom] using hhalt
      · simpa [MultiTapeTM.runFrom, ha] using hout
    · rintro ⟨rp, hrp, hlastH, hlastOut⟩
      rw [hlast_eq rp hrp hlastH, hout] at hlastOut
      simp only [List.cons.injEq, and_true, decide_eq_true_eq] at hlastOut
      exact hlastOut

/-- **`CSPACE ⊆ coCNSPACE`**, via complement closure of `CSPACE`. -/
theorem CSPACE_subset_coCNSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    CSPACE enc s c ⊆ coCNSPACE enc s c :=
  fun _ hA => CSPACE_subset_CNSPACE (compl_mem_CSPACE hA)

/-- **`CL ⊆ CNL`**: every deterministic catalytic logspace language is decided by a
nondeterministic catalytic logspace machine. -/
theorem CL_subset_CNL {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ CNL enc :=
  fun _ ⟨d, p, h⟩ => ⟨d, p, CSPACE_subset_CNSPACE h⟩

/-- **`CL ⊆ coCNL`**: every deterministic catalytic logspace language lies in `coCNL` (via
`coCL = CL` and `CL ⊆ CNL`). -/
theorem CL_subset_coCNL {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ coCNL enc :=
  fun _ hA => CL_subset_CNL (compl_mem_CL hA)

/-- **`NL ⊆ CNL`**: every nondeterministic logarithmic-space language belongs to `CNL` (via
`NL ⊆ CL ⊆ CNL`). -/
theorem NL_subset_CNL {α : Type} {enc : α ↪ List Bool} : NL enc ⊆ CNL enc :=
  NL_subset_CL.trans CL_subset_CNL

/-- **Monotonicity of `CNSPACE` in the catalyst length**: if `c₁ ≤ c₂` and `c₂` is admissible for
clean space `s`, then `CNSPACE enc s c₁ ⊆ CNSPACE enc (fun n => D * (s n + 1)) c₂` for a uniform
constant `D`. -/
theorem CNSPACE_mono_catalyst {α : Type} {enc : α ↪ List Bool} {s c₁ c₂ : ℕ → ℕ}
    (hle : ∀ n, c₁ n ≤ c₂ n) (hc₂ : AdmissibleCatalystBound s c₂) :
    ∃ D : ℕ, CNSPACE enc s c₁ ⊆ CNSPACE enc (fun n => D * (s n + 1)) c₂ := by
  rcases Set.eq_empty_or_nonempty (CNSPACE enc s c₁) with h | ⟨A₀, hA₀⟩
  · exact ⟨1, by simp [h]⟩
  obtain ⟨D, hD5, hprep⟩ := exists_prep_encNat_catalytic hA₀.1.computable
  refine ⟨D, fun A ⟨haddr₁, k, State, hFin, ntm, hdec⟩ => ?_⟩
  obtain ⟨kP, StateP, hFinP, tm₀, emb, hembLast, htm₀⟩ := hprep k
  refine ⟨hc₂.mono_space fun n => by nlinarith, kP + k + 1, _, inferInstance,
    seqGateNTM tm₀ emb ntm, fun a τ₂ (hτ₂ : τ₂.length = c₂ (enc a).length) => ?_⟩
  set n := (enc a).length
  obtain ⟨hcc, hns, ⟨T, hT⟩, hrest, hiff⟩ := hdec a (τ₂.take (c₁ n)) (by simp [hτ₂, hle n, n])
  obtain ⟨t₀, hhalt0, hrun0, hP0, hpos0, hcp0⟩ := htm₀ (enc a) τ₂
  have hbinAll p hp cfg hcfg := (hcc p hp cfg hcfg).2
  have hinv p hp := seqGateNTM_inv_runPath (haddr₁.addr n) hhalt0 hrun0 (hcp0 ntm.q₀) hbinAll p hp
  refine ⟨fun p hp cfg ⟨i, hi⟩ => hi ▸ ?_, fun p hp => seqGateNTM_inv_nonstuck hhalt0 hrun0 hbinAll
      hns (hinv p hp), ⟨t₀ + T * (2 * s n + 10), fun p hp (htime : _ ≤ p.length) => ?_⟩,
    fun p hp hH => (seqGateNTM_inv_halted hrun0 (hinv p hp) hH).elim fun vp ⟨hvp, hvpH, _, hcat⟩ =>
      hembLast ▸ gateCouple_restores fun z => by simpa [hrest vp hvp hvpH] using hcat z, ?_⟩
  · rcases hinv (p.take i) (by simpa using hp) with ⟨hn, hEq⟩ | ⟨_, _, hEq, vp, hvp, hb⟩
    · exact (by simpa using hEq : p.toFun i = _) ▸
        ⟨(hP0 _ hn.le).1, show IsBinaryCatalytic (c₂ n) _ _ from hτ₂ ▸ (hP0 _ hn.le).2⟩
    · have ⟨hcv, hbv⟩ := hcc vp hvp _ vp.last_mem
      exact (by simpa using hEq : p.toFun i = _) ▸ embed_clean_cat hD5 hembLast hpos0 (hb.elim
        (fun ⟨⟨_, _, hpc, _, hg⟩, _⟩ => hg ▸ gateCfg_clean_cat (hle _) hτ₂ hcv hbv (by simp) hpc)
        fun ⟨_, r, ⟨_, _, _, _, _, hr, _, hpc, _, hp', hg⟩, _⟩ =>
          hg ▸ gateCfg_clean_cat (hle _) hτ₂ hcv hbv (hp' r hr.le).1 hpc)
  · by_contra hnH
    have hsub := Nat.le_sub_of_add_le' htime
    rcases hinv p hp with ⟨hn, _⟩ | ⟨_, _, hEq, vp, hvp,
        ⟨hcp, hnt⟩ | ⟨_, _, ⟨q', _, _, _, hq', _⟩, hnt⟩⟩
    · omega
    · have h0 := hnt (mt (fun h => hEq.symm ▸ (liftP1_halted ..).mpr h) hnH)
      exact hnH (hEq.symm ▸ (liftP1_halted ..).mpr
        (hcp.halted_and_output.1.mpr (hT vp hvp (show T ≤ vp.length by nlinarith))))
    · exact Option.some_ne_none q' (hq'.symm.trans (hT vp hvp (show T ≤ vp.length by nlinarith)))
  · exact hiff.trans ⟨fun ⟨vp, hvp, hvH, hvOut⟩ => (seqGateNTM_forward (haddr₁.addr n) hhalt0 hrun0
      (hcp0 _) hbinAll vp hvp).elim fun p ⟨hpH, _, hpL, hcp⟩ => ⟨p, hpH, hpL.symm ▸
        (liftP1_halted ..).mpr (hcp.halted_and_output.1.mpr hvH), hpL.symm ▸
        hcp.halted_and_output.2.trans hvOut⟩, fun ⟨p, hp, hH, hOut⟩ => (seqGateNTM_inv_halted hrun0
          (hinv p hp) hH).elim fun vp h => ⟨vp, h.1, h.2.1, h.2.2.1 ▸ hOut⟩⟩

end Cslib.Complexity
