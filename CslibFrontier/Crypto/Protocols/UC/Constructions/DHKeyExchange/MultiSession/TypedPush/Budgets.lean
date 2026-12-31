/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Defs
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# External-Query Budgets and Pre-State Tightness for Multi-Session DHKE Simulator

Original library infrastructure (independent formulation; no cited quantitative theorem, zero
computational hardness assumptions) establishing exact per-activation external-query budgets
(`Machine.IsExtQueryBounded`) and sharp pre-state tightness (`dhMultiSim_isExtQueryBounded_iff`) for
the joint multi-session Diffie-Hellman simulator `dhMultiSim F SID` (supplying the external-query
inputs for the pull-to-push bridge `ucTypedPushSystem`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.dhMultiSimExtQueries`: exact worst-case external
  `fkeGroupMulti` queries per activation of `dhMultiSim F SID κ C`: `1` when both parties are
  corrupted (`0 ∈ C ∧ 1 ∈ C`) and `3` otherwise (`∅`, `{0}`, `{1}`).

## Main results

* `dhMultiSim_isExtQueryBounded`, `dhMultiSim_isExtQueryBounded_three`: per-activation
  external-query upper bounds across all static corruption sets `C : Finset (Fin 2)` (private
  `dhResolveExps` coin draws are uncharged).
* `dhMultiSim_isExtQueryBounded_iff`: exact characterization across all four corruption sets
  (combining the upper bounds with explicit pre-state tightness refutations).

## Scope and model boundary

Applies to the pull-model simulator `dhMultiSim F SID` (supplying the `IsExtQueryBounded` inputs
for `ucTypedPushSystem` in `MultiSession.TypedPush`) in the fixed two-party (`Fin 2`),
static-corruption (`C : Finset (Fin 2)`, shared across all `sid : SID`), word-port UC model; no
equivalence with polynomial-time ITM UC [Canetti2020] is claimed.
`Machine.IsExtQueryBounded` quantifies over all simulator pre-states and all untruncated backdoor
replies, so the lower-bound direction of `dhMultiSim_isExtQueryBounded_iff` constructs explicit
pre-states exhibiting the `3`-query flush path (`dhMultiSimExtQueries C = 3`) for single-party and
empty corruption. Reachability of the `3`-query flush path from the empty initial state `[]` at
`C = {0}` is proved in `MultiSession.TypedPush.Sharpness`.
Private `dhResolveExps` sampling draws do not count as external queries or extra scheduler steps.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]: joint
  multi-session ideal functionalities.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability

/-! ### 1. Exact per-activation external-query budgets for `dhMultiSim` -/

/-- Exact worst-case number of external `fkeGroupMulti` queries issued in a single activation of
`dhMultiSim F SID κ C`: `1` when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`) and `3` otherwise
(`∅`, `{0}`, `{1}`), with private `dhResolveExps` coin draws uncharged. -/
@[expose] def dhMultiSimExtQueries (C : Finset (Fin 2)) : ℕ :=
  if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then 1 else 3

private theorem dhMultiCallBackdoors_isExtQueryBounded (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} (sid : SID) (qs : List KeBackdoor) :
    ProbOracleComp.IsQueryBounded (dhMultiCallBackdoors F sid qs) qs.length := by
  induction qs with
  | nil => exact OracleComp.IsCostBounded.pure () 0
  | cons q rest ih =>
    have hq : ProbOracleComp.IsQueryBounded
        ((fun _ => ()) <$> queryNet (NetQ := KeMultiGroupNetQ SID) (NetR := KeGroupNetR F)
          (.inr (.inr ⟨sid, q⟩))) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query (spec := netSpec (KeMultiGroupNetQ SID)
          (KeGroupNetR F)) (.inr (.inr ⟨sid, q⟩)))
    change ProbOracleComp.IsQueryBounded
      ((fun _ => ()) <$> queryNet (NetQ := KeMultiGroupNetQ SID) (NetR := KeGroupNetR F)
        (.inr (.inr ⟨sid, q⟩)) >>= fun _ => dhMultiCallBackdoors F sid rest) (rest.length + 1)
    exact (hq.bind fun _ => ih).mono (by omega)

private theorem dhFlushBackdoor_length_eq_zero_of_corruptBoth (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (d : F.Desc) (e : DhExps) (auth : DuplexState) :
    (dhFlushBackdoor F C d e auth).length = 0 := by
  simp [dhFlushBackdoor, h0, h1]

/-- `dhMultiSim F SID κ C` issues at most `dhMultiSimExtQueries C` external backdoor queries per
activation across all states and untruncated replies (`1` for `{0, 1}`, `3` otherwise). -/
theorem dhMultiSim_isExtQueryBounded (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) :
    (dhMultiSim F SID κ C).IsExtQueryBounded (dhMultiSimExtQueries C) := by
  have hq : ∀ x : KeMultiGroupNetQ SID,
      ProbOracleComp.IsQueryBounded (queryNet (NetR := KeGroupNetR F) x) 1 :=
    fun x => ProbOracleComp.IsQueryBounded.query
      (spec := netSpec (KeMultiGroupNetQ SID) (KeGroupNetR F)) x
  intro q s
  dsimp only [dhMultiSimExtQueries]
  rcases q with ⟨i, inp⟩ | ⟨⟨⟩ | a⟩
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (by split_ifs <;> omega)
  · refine ((hq _).bind (m := 0) fun r => ?_).mono (by split_ifs <;> omega)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  · by_cases hboth : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C
    · refine ((hq _).bind (m := 0) fun r => ?_).mono (by simp [hboth])
      cases r with
      | inl _ => exact OracleComp.IsCostBounded.pure _ 0
      | inr st =>
        by_cases hact : C ≠ ∅ ∨ st.req0 ∨ st.req1
        · simp only [hact, ↓reduceIte]
          refine ProbOracleComp.isCostBounded_sample_bind fun e => ?_
          refine ((dhMultiCallBackdoors_isExtQueryBounded F _ _).mono ?_).bind
            fun _ => OracleComp.IsCostBounded.pure _ 0
          rw [dhFlushBackdoor_length_eq_zero_of_corruptBoth F hboth.1 hboth.2]
        · simp only [hact, ↓reduceIte]
          exact OracleComp.IsCostBounded.pure _ 0
    · refine ((hq _).bind (m := 2) fun r => ?_).mono (by simp [hboth])
      cases r with
      | inl _ => exact OracleComp.IsCostBounded.pure _ 2
      | inr st =>
        by_cases hact : C ≠ ∅ ∨ st.req0 ∨ st.req1
        · simp only [hact, ↓reduceIte]
          refine ProbOracleComp.isCostBounded_sample_bind fun e => ?_
          refine ((dhMultiCallBackdoors_isExtQueryBounded F _ _).mono ?_).bind
            fun _ => OracleComp.IsCostBounded.pure _ 0
          exact dhFlushBackdoor_length_le F C st.desc e _
        · simp only [hact, ↓reduceIte]
          exact OracleComp.IsCostBounded.pure _ 2

/-- Uniform corruption-independent upper bound: `dhMultiSim F SID κ C` issues at most `3` external
backdoor queries per activation for every `C : Finset (Fin 2)`. -/
theorem dhMultiSim_isExtQueryBounded_three (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) :
    (dhMultiSim F SID κ C).IsExtQueryBounded 3 :=
  (dhMultiSim_isExtQueryBounded F SID κ C).mono <| by
    dsimp only [dhMultiSimExtQueries]
    split_ifs <;> omega

/-! ### 2. Sharp pre-state tightness refutations across all corruption sets -/

private theorem two_le_of_extQB_callBackdoors_pair (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} (sid : SID) (b₁ b₂ : KeBackdoor) {α : Type}
    {k : Unit → ProbOracleComp (netSpec (KeMultiGroupNetQ SID) (KeGroupNetR F)) α} {n : ℕ}
    (h : ProbOracleComp.IsQueryBounded (dhMultiCallBackdoors F sid [b₁, b₂] >>= k) n) :
    2 ≤ n := by
  dsimp only [dhMultiCallBackdoors, List.foldlM_cons, List.foldlM_nil, queryNet] at h
  simp only [map_eq_bind_pure_comp] at h
  obtain ⟨h1, hk1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  have hk1' := hk1 (.inl none)
  simp only [Sum.elim_inr] at hk1'
  obtain ⟨h2, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hk1'
  simp only [Sum.elim_inr] at h1 h2
  omega

private theorem not_dhMultiSim_isExtQueryBounded_zero (F : DecodablePrimeOrderGroupFamily)
    (SID : Type) [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) :
    ¬ (dhMultiSim F SID κ C).IsExtQueryBounded 0 := by
  intro h
  have hs := h (.inr (.inl ())) []
  dsimp only [dhMultiSim, StateT.run, queryNet] at hs
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp hs).1
  simp only [Sum.elim_inr] at h1
  omega

private theorem not_dhMultiSim_isExtQueryBounded_two_of_leak
    (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID] (sid₀ : SID) (κ : ℕ)
    (C : Finset (Fin 2)) (st0 : KeGroupStatus F) (auth : DuplexState) (i : Fin 2)
    (hsec : auth.secParam = κ) (hact : C ≠ ∅ ∨ st0.req0 ∨ st0.req1)
    (b₁ b₂ : KeBackdoor)
    (hflush : dhFlushBackdoor F C st0.desc ⟨0, 0⟩ (dhSyncAuth F C st0 ⟨0, 0⟩ auth) = [b₁, b₂]) :
    ¬ (dhMultiSim F SID κ C).IsExtQueryBounded 2 := by
  intro h
  let auth₁ := dhSyncAuth F C st0 ⟨0, 0⟩ auth
  let s : List (SID × DhSimState) := [(sid₀, { exps := some ⟨0, 0⟩, auth := auth })]
  have hs := h (.inr (.inr (.inr ⟨sid₀, .leak i⟩))) s
  dsimp only [dhMultiSim, StateT.run, queryNet] at hs
  obtain ⟨_, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hs
  have hk' := hk (.inr st0)
  have hget : (assocGet s sid₀).getD { auth := { secParam := κ } } =
      { exps := some ⟨0, 0⟩, auth := auth } := by simp [s, assocGet]
  have hres : dhResolveExps F κ st0.desc (some ⟨0, 0⟩) = pure ⟨0, 0⟩ := by
    simp [dhResolveExps]
  have hsec' : ({ secParam := κ, slot0 := auth.slot0, slot1 := auth.slot1 } : DuplexState) =
      auth := by
    cases auth
    simpa using hsec.symm
  have hstep : (DuplexState.routed (fun _ _ => true) C (.inr (.leak i)) auth₁).2 = auth₁ := by
    simp [DuplexState.routed, routedPure, routeNet, DuplexState.backdoor]
  simp only [Sum.elim_inr, routedNetSID_inr, routedNetToSingle_inr, hget] at hk'
  have hk'' : ProbOracleComp.IsQueryBounded
      (dhMultiCallBackdoors F sid₀ [b₁, b₂] >>=
        fun _ => pure ((Sum.inr (Sum.inr (DuplexState.routed (fun _ _ => true) C
          (.inr (.leak i)) auth₁).1) : DhMultiRealR F),
          assocSet s sid₀ { exps := some ⟨0, 0⟩, auth := auth₁ }))
      (2 - 1) := by
    simpa only [PFunctor.FreeM.bind_eq_bind, bind_pure_comp, map_eq_bind_pure_comp,
      pure_bind, ite_eq_left hact, hsec', hres, ProbOracleComp.sample_pure,
      auth₁, hstep, hflush] using hk'
  have h2 := two_le_of_extQB_callBackdoors_pair F sid₀ _ _ hk''
  omega

private theorem not_dhMultiSim_isExtQueryBounded_two_of_honest_corrupt
    (F : DecodablePrimeOrderGroupFamily) (d₀ : F.Desc) {SID : Type} [DecidableEq SID]
    (sid₀ : SID) (κ : ℕ) {C : Finset (Fin 2)} {j : Fin 2} (hj : j ∉ C) (hi : 1 - j ∈ C) :
    ¬ (dhMultiSim F SID κ C).IsExtQueryBounded 2 := by
  set i : Fin 2 := 1 - j
  let st0 : KeGroupStatus F := { desc := d₀, req0 := false, req1 := false }
  let w : List Bool := F.encode d₀ (F.generator d₀)
  let auth : DuplexState :=
    DuplexState.set { secParam := κ } i { msg := some w, released := true }
  have hsec : auth.secParam = κ := by fin_cases j <;> rfl
  have hder : deriveKey F d₀ 0 w =
      some (F.encode d₀ ((0 : ZMod (F.order d₀)) • F.generator d₀)) := by
    rw [deriveKey_eq_decode]
    simp [w, F.decode_encode]
  have hsync : dhSyncAuth F C st0 ⟨0, 0⟩ auth = auth := by
    fin_cases j <;> simp [dhSyncAuth, st0, KeGroupStatus.req, auth, DuplexState.set, i]
  have hflush : dhFlushBackdoor F C st0.desc ⟨0, 0⟩ (dhSyncAuth F C st0 ⟨0, 0⟩ auth) =
      [.setKey (F.encode d₀ ((0 : ZMod (F.order d₀)) • F.generator d₀)), .deliver j] := by
    have h01 : (1 : Fin 2) - 0 = 1 := rfl
    rw [hsync]
    fin_cases j
    · simp [i, st0, dhFlushBackdoor, h01, show (0 : Fin 2) ∉ C from hj,
        show (1 : Fin 2) ∈ C from hi, auth, DuplexState.get, DuplexState.set, DhExps.get, hder]
    · simp [i, st0, dhFlushBackdoor, h01, show (1 : Fin 2) ∉ C from hj,
        show (0 : Fin 2) ∈ C from hi, auth, DuplexState.get, DuplexState.set, DhExps.get, hder]
  exact not_dhMultiSim_isExtQueryBounded_two_of_leak F sid₀ κ C st0 auth i hsec
    (Or.inl (Finset.ne_empty_iff_nonempty.mpr ⟨i, hi⟩)) _ _ hflush

private theorem not_dhMultiSim_isExtQueryBounded_two_empty (F : DecodablePrimeOrderGroupFamily)
    (d₀ : F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID) (κ : ℕ) :
    ¬ (dhMultiSim F SID κ ∅).IsExtQueryBounded 2 := by
  let st0 : KeGroupStatus F := { desc := d₀, req0 := true, req1 := false }
  let auth : DuplexState :=
    { secParam := κ, slot0 := { released := true }, slot1 := { released := true } }
  have hflush : dhFlushBackdoor F ∅ st0.desc ⟨0, 0⟩ (dhSyncAuth F ∅ st0 ⟨0, 0⟩ auth) =
      [.deliver 0, .deliver 1] := by
    have h0r : (dhSyncAuth F ∅ st0 ⟨0, 0⟩ auth).slot0.released = true := by
      simp [dhSyncAuth, st0, auth, AuthSlot.submit, DuplexState.get, DuplexState.set]
    have h1r : (dhSyncAuth F ∅ st0 ⟨0, 0⟩ auth).slot1.released = true := by
      simp [dhSyncAuth, st0, auth, AuthSlot.submit, DuplexState.get, DuplexState.set]
    simp [st0, dhFlushBackdoor, h0r, h1r, show (1 : Fin 2) - 0 = 1 from rfl]
  exact not_dhMultiSim_isExtQueryBounded_two_of_leak F sid₀ κ ∅ st0 auth 0 rfl
    (Or.inr (Or.inl rfl)) _ _ hflush

/-- Exact characterization of `Machine.IsExtQueryBounded` for `dhMultiSim F SID κ C` across all
four static corruption sets when `F.Desc` and `SID` are nonempty. -/
theorem dhMultiSim_isExtQueryBounded_iff (F : DecodablePrimeOrderGroupFamily)
    (hD : Nonempty F.Desc) (SID : Type) [DecidableEq SID] [Nonempty SID]
    (κ : ℕ) (C : Finset (Fin 2)) (q : ℕ) :
    (dhMultiSim F SID κ C).IsExtQueryBounded q ↔ dhMultiSimExtQueries C ≤ q := by
  refine ⟨fun h => ?_, fun hq => (dhMultiSim_isExtQueryBounded F SID κ C).mono hq⟩
  obtain ⟨d₀⟩ := hD
  obtain ⟨sid₀⟩ := ‹Nonempty SID›
  dsimp only [dhMultiSimExtQueries]
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp only [h0, h1, and_self, and_false, false_and, ↓reduceIte]
  · by_contra hlt
    have h0q : q = 0 := by omega
    subst h0q
    exact not_dhMultiSim_isExtQueryBounded_zero F SID κ C h
  · by_contra hlt
    exact not_dhMultiSim_isExtQueryBounded_two_of_honest_corrupt F d₀ sid₀ κ
      (j := 1) h1 (by simpa only [show (1 : Fin 2) - 1 = 0 from rfl] using h0)
      (h.mono (by omega))
  · by_contra hlt
    exact not_dhMultiSim_isExtQueryBounded_two_of_honest_corrupt F d₀ sid₀ κ
      (j := 0) h0 (by simpa only [show (1 : Fin 2) - 0 = 1 from rfl] using h1)
      (h.mono (by omega))
  · by_contra hlt
    have hC : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i => by
      fin_cases i
      · exact h0
      · exact h1
    subst hC
    exact not_dhMultiSim_isExtQueryBounded_two_empty F d₀ sid₀ κ (h.mono (by omega))

end Cslib.Crypto.Protocols.UC.TypedPush

end
