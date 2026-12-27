/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Single-Slot Simulator Lifting and Steady Heterogeneous Composition

Generic single-slot (`0` of `m + 1`) simulator lifting, strict-PPT certification, and steady
heterogeneous strict-PPT composition infrastructure in this library's fixed-`n`, static-corruption,
pull-based word-port UC model (#1212; unresolved scope tracked under #1212 / #5293 / #10521;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed).

## Main definitions

* `Cslib.Crypto.Protocols.UC.singleSlotPort`, `singleSlotProto`: dependent `Fin (m + 1)`
  combinators placing slot `0` atop a `Fin m` tail family.
* `Cslib.Crypto.Protocols.UC.singleSlotSub0ReplyBack`, `singleSlotLiftSub0`, `hetNon0Reply`,
  `singleSlotSim`, `singleSlotSimFamily`: single-slot simulator lifting session `0` via `S₀`.
* `Cslib.Crypto.Protocols.UC.singleSlotSimAt`: `singleSlotSim` against an arbitrary `Fin (m + 1)`
  network family.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.singleSlotSim`: strict-PPT `singleSlotSim` wrapper.

## Main results

* `Cslib.Crypto.Protocols.UC.singleSlotSim_polyBounded`: polynomial call-budget preservation
  (`p + 1`) for `singleSlotSim`.
* `Cslib.Crypto.Protocols.UC.exec_singleSlotSim_eq`: exact program equality between executing any
  protocol `P` against `singleSlotSim` and against `hetMultiHybridSim (singleSlotSimFamily S₀)`.
* `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_singleSlot_le`: concrete UC lifting bound
  when replacing session `0` (`π₀ ⇝ φ₀`).
* `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_singleSlotAt_le`: the same bound against an
  arbitrary subroutine family.
* `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.singleSlotSim`: `Adversary.IsPPT` preservation for
  `singleSlotSim`.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.singleSlotSim`,
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.singleSlotSimAt`: preservation of
  `SteadyAdversaryAdmissible`, so an outer simulator can be composed with the lifted one.
* `Cslib.Crypto.Protocols.UC.composeHetFamily_isPPT_of_steady`: a steady, cost-bounded hybrid of
  arbitrary arity `m : ℕ` (including `m = 0`) over arbitrary strict-PPT sessions is strict PPT.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Part A: Single-slot simulator and exact execution lifting -/

section SingleSlotSim

variable {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut : Fin (m + 1) → Type}
  {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}

/-- Lift a slot-`0` word port and a `Fin m` tail port family to a dependent `Fin (m + 1)` family. -/
@[expose] def singleSlotPort {NQ₀ NR₀ : Type} (back₀ : WordPort NQ₀ NR₀)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)) :
    (j : Fin (m + 1)) → WordPort (Fin.cases (motive := fun _ => Type) NQ₀ TailNQ j)
      (Fin.cases (motive := fun _ => Type) NR₀ TailNR j) :=
  Fin.cases (motive := _) back₀ tailBack

/-- Lift a slot-`0` protocol and a `Fin m` tail protocol family to `Fin (m + 1)`. -/
@[expose] def singleSlotProto {NQ₀ NR₀ : Type}
    (π₀ : Protocol n (SubIn 0) (SubOut 0) NQ₀ NR₀)
    (tail : (e : Fin m) → Protocol n (SubIn e.succ) (SubOut e.succ) (TailNQ e) (TailNR e)) :
    (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j)
      (Fin.cases (motive := fun _ => Type) NQ₀ TailNQ j)
      (Fin.cases (motive := fun _ => Type) NR₀ TailNR j) :=
  Fin.cases (motive := _) π₀ tail

/-- Extract a session-`0` backdoor reply from a composed `HetMultiNetQ (m + 1)` reply. -/
@[expose] def singleSlotSub0ReplyBack :
    RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) ×
          RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i))) →
      RoutedNetR (SubOut 0) NR₂₀
  | .inr (.inr r) =>
      (hetReplyPkg (m + 1) SubOut (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR)).proj 0 r
  | _ => .inl none

/-- Lift a session-`0` simulator query computation to the composed heterogeneous network. -/
@[expose] def singleSlotLiftSub0 {α : Type}
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)) α) :
    ProbOracleComp
      (netSpec
        (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
          RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₂₀ TailNQ j)))
        (RoutedNetR Out
          (NetR ⊕ ((i : Fin (m + 1)) ×
            RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i)))))
      α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => OracleComp.query (.inl k))
      fun q => (singleSlotSub0ReplyBack (Out := Out) (NetR := NetR) (SubOut := SubOut)
          (NR₂₀ := NR₂₀) (TailNR := TailNR)) <$>
        ProbOracleComp.query (.inr (.sub 0 q)))
    prog

/-- Extract a tail (`e.succ`) subroutine reply from a composed `HetMultiNetQ (m + 1)` reply,
falling back to `.inr (.inr ⟨e.succ, .inl none⟩)` on unexpected shapes or index mismatches. -/
@[expose] def hetNon0Reply (e : Fin m) :
    RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) ×
        RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i))) →
      RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) ×
        RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR i)))
  | .inr (.inr r) =>
      .inr (.inr ⟨e.succ,
        (hetReplyPkg (m + 1) SubOut (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR)).proj
          e.succ r⟩)
  | _ => .inr (.inr ⟨e.succ, .inl none⟩)

/-- Composed single-slot simulator replacing only session `0` via `S₀`, forwarding outer and
`j = e.succ` subroutine queries identically. -/
@[expose] def singleSlotSim (In Out NetQ NetR : Type)
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)) :
    Adversary n
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j)))
      (RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) ×
          RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR i))))
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₂₀ TailNQ j)))
      (RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) ×
          RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i)))) :=
  fun κ C =>
    { State := (S₀ κ C).State
      init := (S₀ κ C).init
      handle := fun q s => match q with
        | .inl p => (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inl p)
        | .inr (.outer nq) =>
            (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inr (.outer nq))
        | .inr (.sub j sq) => Fin.cases (motive := fun j => RoutedNetQ n (SubIn j)
            (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j) → _)
          (fun q₀ => singleSlotLiftSub0 ((fun x => (Sum.inr (Sum.inr ⟨(0 : Fin (m + 1)), x.1⟩),
            x.2)) <$> ((S₀ κ C).handle q₀).run s)) (fun e qₑ => (fun r => (hetNon0Reply
              (NR₁₀ := NR₁₀) e r, s)) <$> ProbOracleComp.query (.inr (.sub e.succ qₑ))) j sq }

/-- Heterogeneous simulator family placing `S₀` at session `0` and `dummyAdversary` at every
tail session `e.succ`. -/
@[expose] def singleSlotSimFamily
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)) :
    (j : Fin (m + 1)) → Adversary n
      (RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j))
      (RoutedNetR (SubOut j) (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR j))
      (RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₂₀ TailNQ j))
      (RoutedNetR (SubOut j) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR j)) :=
  Fin.cases (motive := _) S₀ fun _ => dummyAdversary n _ _

/-- Single-slot composition `singleSlotSim In Out NetQ NetR S₀` of a `p`-bounded session-`0`
simulator has polynomial call budget `p + 1`. -/
theorem singleSlotSim_polyBounded
    {S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)} {p : Polynomial ℕ}
    (hS : S₀.PolyBounded p) :
    (singleSlotSim (TailNQ := TailNQ) (TailNR := TailNR) In Out NetQ NetR S₀).PolyBounded
      (p + 1) := fun κ C => by
  have hM := hS κ C
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  refine ⟨hM.1.mono (Nat.le_succ _), fun q s => ?_⟩
  match q with
  | .inl _ | .inr (.outer _) =>
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query _)).mono (Nat.le_add_left _ _)
  | .inr (.sub j sq) =>
    cases j using Fin.cases with
    | zero =>
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr (hM.2 sq s)).interpret fun
        | .inl _ => .query _
        | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query _)).mono (Nat.le_succ _)
    | succ _ =>
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query _)).mono (Nat.le_add_left _ _)

private abbrev HNQ (m n : ℕ) (SubIn : Fin (m + 1) → Type) (NQ₀ : Type) (TailNQ : Fin m → Type)
    (j : Fin (m + 1)) :=
  RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₀ TailNQ j)

private abbrev HNR (m : ℕ) (SubOut : Fin (m + 1) → Type) (NR₀ : Type) (TailNR : Fin m → Type)
    (j : Fin (m + 1)) :=
  RoutedNetR (SubOut j) (Fin.cases (motive := fun _ => Type) NR₀ TailNR j)

private abbrev SSAdversary (n : ℕ) (SubIn0 SubOut0 NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type) :=
  Adversary n (RoutedNetQ n SubIn0 NQ₁₀) (RoutedNetR SubOut0 NR₁₀)
    (RoutedNetQ n SubIn0 NQ₂₀) (RoutedNetR SubOut0 NR₂₀)

/-- Two adversaries related by a state map `f` that commutes with every activation interact with a
program identically. -/
theorem link_liftAdversary_eq_of_map_state {n : ℕ} {In Out NQ NR AQ AR α : Type}
    {A₁ A₂ : Machine (netSpec NQ NR) (netSpec AQ AR)}
    (h : ∃ f : A₂.State → A₁.State, A₁.init = f <$> A₂.init ∧
      ∀ q s, (A₁.handle q).run (f s) = Prod.map _root_.id f <$> (A₂.handle q).run s)
    (prog : ProbOracleComp (execSpec n In Out AQ AR) α) :
    (liftAdversary (n := n) (In := In) (Out := Out) A₁).link prog =
      (liftAdversary (n := n) (In := In) (Out := Out) A₂).link prog := by
  obtain ⟨f, hinit, hstep⟩ := h
  have hlift : ∀ q s, ((liftAdversary (n := n) (In := In) (Out := Out) A₁).handle q).run (f s) =
      Prod.map _root_.id f <$>
        ((liftAdversary (n := n) (In := In) (Out := Out) A₂).handle q).run s := by
    rintro (p | q) s
    · simp only [liftAdversary, Machine.liftRight, StateT.run_lift, bind_pure_comp, Functor.map_map]
      rfl
    · change Machine.liftRightProgram (partySpec n In Out) ((A₁.handle q).run (f s)) =
        Prod.map _root_.id f <$> Machine.liftRightProgram (partySpec n In Out) ((A₂.handle q).run s)
      rw [hstep q s, Machine.liftRightProgram_map]
  dsimp only [Machine.link]
  refine (congrArg (· >>= _) ((congrArg ProbOracleComp.sample hinit).trans
    (ProbOracleComp.sample_map _ _))).trans ((bind_map_left f _ _).trans (bind_congr fun s => ?_))
  exact (congrArg (Prod.fst <$> ·) (Machine.runFrom_map_state
    (liftAdversary A₁) (liftAdversary A₂) f hlift prog s)).trans (Functor.map_map _ _ _)

/-- Running any protocol `P` against `singleSlotSim In Out NetQ NetR S₀` is the exact same program
as running `P` against `hetMultiHybridSim (singleSlotSimFamily S₀)`, via the adversary-level state
representation `s ↦ Fin.cons s (fun _ => PUnit.unit)`. -/
theorem exec_singleSlotSim_eq
    (P : Protocol n In Out
      (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₂₀ TailNQ j))
      (NetR ⊕ ((i : Fin (m + 1)) ×
        RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i))))
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j)))
      (RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) ×
          RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR i)))))
    (κ : ℕ) (z : List Bool) :
    exec P (singleSlotSim In Out NetQ NetR S₀) C Z κ z =
      exec P (hetMultiHybridSim (singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀))
        C Z κ z := by
  let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
  let repA : (S₀ κ C).State → (j : Fin (m + 1)) → (Sfam j κ C).State :=
    fun s => Fin.cons s (fun _ => PUnit.unit)
  have hinit : OracleComp.pi (fun j => (Sfam j κ C).init) = repA <$> (S₀ κ C).init :=
    (OracleComp.pi_succ fun j => (Sfam j κ C).init).trans
      ((bind_congr fun s =>
        (congrArg (Fin.cons (α := fun j => (Sfam j κ C).State) s <$> ·)
          (OracleComp.pi_pure (α := fun _ : Fin m => PUnit) (fun _ => PUnit.unit))).trans
          (map_pure _ _)).trans (bind_pure_comp repA (S₀ κ C).init))
  simp only [exec, execMachine, Machine.run_comp]
  refine (congrArg (corruptRouter C (P κ C)).run ?_).symm
  rw [hetMultiHybridSim_apply]
  apply link_liftAdversary_eq_of_map_state
  refine ⟨repA, hinit, fun q s => ?_⟩
  match q with
  | .inl _ | .inr (.outer _) =>
    refine ((StateT.run_lift _ _).trans (bind_pure_comp _ _)).trans
      ((Functor.map_map _ _ _).trans ?_)
    symm
    exact Functor.map_map _ _ _
  | .inr (.sub j sq) =>
    cases j using Fin.cases with
    | zero =>
      have hupd : ∀ s' : (Sfam 0 κ C).State, Function.update (repA s) 0 s' = repA s' := fun s' =>
        funext (Fin.cases (Function.update_self 0 s' (repA s)) fun e =>
          Function.update_of_ne (Fin.succ_ne_zero e) s' (repA s))
      refine (OracleComp.interpret_map _ _ _).trans ?_
      symm
      refine (congrArg (Prod.map _root_.id repA <$> ·) (OracleComp.interpret_map _ _ _)).trans
        ((Functor.map_map _ _ _).trans ?_)
      refine congr (congrArg Functor.map (funext fun x => Prod.ext rfl (hupd x.2).symm)) ?_
      refine congrArg (OracleComp.interpret · _) (funext fun q' => by
        cases q' with
        | inl _ => rfl
        | inr _ => exact congrArg (· <$> _) (funext fun r => by rcases r with _ | (_ | _) <;> rfl))
    | succ e =>
      have hupd : Function.update (repA s) e.succ (PUnit.unit : (Sfam e.succ κ C).State) =
          repA s := Function.update_eq_self e.succ (repA s)
      let sq' : RoutedNetQ n (SubIn e.succ) (TailNQ e) := sq
      have hdm : ((dummyAdversary n _ (RoutedNetR (SubOut e.succ) (TailNR e)) κ C).handle
          sq').run PUnit.unit = (fun r => (r, PUnit.unit)) <$> ProbOracleComp.query sq' :=
        (StateT.run_lift _ _).trans (bind_pure_comp _ _)
      refine (OracleComp.interpret_map _ _ _).trans
        ((congrArg (_ <$> ·) ((congrArg (OracleComp.interpret _) hdm).trans
          ((OracleComp.interpret_map _ _ _).trans
            (congrArg (_ <$> ·) (ProbOracleComp.interpret_query _ _ sq'))))).trans ?_)
      refine (Functor.map_map _ _ _).trans ((Functor.map_map _ _ _).trans ?_)
      symm
      exact (Functor.map_map _ _ _).trans (congrArg (· <$> _) (funext fun r =>
        Prod.ext (by rcases r with _ | (_ | _) <;> rfl) hupd.symm))

/-- Concrete single-slot lifting bound: replacing session `0` (`π₀ ⇝ φ₀`) via `singleSlotSim S₀`
is bounded directly by session `0`'s advantage against `hetSessionHopEnv ... 0`. -/
theorem advantage_composeHetFamily_singleSlot_le
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (π₀ : Protocol n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀)
    (φ₀ : Protocol n (SubIn 0) (SubOut 0) NQ₂₀ NR₂₀)
    (tail : (e : Fin m) → Protocol n (SubIn e.succ) (SubOut e.succ) (TailNQ e) (TailNR e))
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)) (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j => RoutedNetQ n (SubIn j)
        (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × RoutedNetR (SubOut i)
        (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR i))))) (κ : ℕ) (z : List Bool) :
    let π := singleSlotProto π₀ tail
    let φ := singleSlotProto φ₀ tail
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    advantage (composeHetFamily ρ π) (composeHetFamily ρ φ) (dummyAdversary n _ _)
        (singleSlotSim In Out NetQ NetR S₀) C Z κ z ≤
      advantage π₀ φ₀ (dummyAdversary n _ _) S₀ C (hetSessionHopEnv C ρ π φ Sfam Z 0) κ z := by
  intro π φ Sfam
  rw [show advantage (composeHetFamily ρ π) (composeHetFamily ρ φ) (dummyAdversary n _ _)
      (singleSlotSim In Out NetQ NetR S₀) C Z κ z = advantage (composeHetFamily ρ π)
      (composeHetFamily ρ φ) (dummyAdversary n _ _) (hetMultiHybridSim Sfam) C Z κ z by
    dsimp only [advantage]
    rw [exec_singleSlotSim_eq]]
  refine (advantage_composeHetFamily_le_sum ρ π φ Sfam C Z κ z).trans_eq ?_
  rw [Fin.sum_univ_succ]
  simp only [show ∀ e : Fin m, advantage (π e.succ) (φ e.succ) (dummyAdversary n _ _) (Sfam e.succ)
      C (hetSessionHopEnv C ρ π φ Sfam Z e.succ) κ z = 0 from
    fun e => Game.advantage_self _, Finset.sum_const_zero, add_zero]
  rfl

private theorem exists_eq_finCases (F : Fin (m + 1) → Type) :
    ∃ (A : Type) (T : Fin m → Type), F = Fin.cases (motive := fun _ => Type) A T :=
  ⟨F 0, fun e => F e.succ, funext (Fin.cases rfl fun _ => rfl)⟩

/-- `singleSlotSim` against an arbitrary network family `(NQ₂, NR₂)` over `Fin (m + 1)`: the
family equals its `Fin.cases` split at slot `0` only propositionally, so the interfaces are
transported along that equality. The session-`0` simulator is unchanged. -/
@[expose] def singleSlotSimAt (In Out NetQ NetR : Type) {NQ₂ NR₂ : Fin (m + 1) → Type}
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) (NQ₂ 0)) (RoutedNetR (SubOut 0) (NR₂ 0))) :
    ExecAdversary n In Out
      (HetMultiNetQ (m + 1) NetQ fun j => RoutedNetQ n (SubIn j) (NQ₂ j))
      (NetR ⊕ ((i : Fin (m + 1)) × RoutedNetR (SubOut i) (NR₂ i)))
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j => RoutedNetQ n (SubIn j)
        (Fin.cases (motive := fun _ => Type) NQ₁₀ (fun e => NQ₂ e.succ) j)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × RoutedNetR (SubOut i)
        (Fin.cases (motive := fun _ => Type) NR₁₀ (fun e => NR₂ e.succ) i)))) :=
  have split (F : Fin (m + 1) → Type) :
      (fun j => Fin.cases (motive := fun _ => Type) (F 0) (fun e => F e.succ) j) = F :=
    funext (Fin.cases rfl fun _ => rfl)
  cast (congrArg₂ (fun NQ NR : Fin (m + 1) → Type => ExecAdversary n In Out
    (HetMultiNetQ (m + 1) NetQ fun j => RoutedNetQ n (SubIn j) (NQ j))
    (NetR ⊕ ((i : Fin (m + 1)) × RoutedNetR (SubOut i) (NR i))) _ _) (split NQ₂) (split NR₂))
    (singleSlotSim In Out NetQ NetR S₀)

/-- Single-slot lifting against an arbitrary subroutine family `φ`: replacing `φ 0` by `π₀` costs at
most any bound `ε` on session `0`'s advantage that is uniform in the session environment. -/
theorem advantage_composeHetFamily_singleSlotAt_le {NQ₂ NR₂ : Fin (m + 1) → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (π₀ : Protocol n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) (NQ₂ 0)) (RoutedNetR (SubOut 0) (NR₂ 0)))
    (C : Finset (Fin n)) (Z) (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (hε : ∀ D, advantage π₀ (φ 0) (dummyAdversary n _ _) S₀ C D κ z ≤ ε) :
    advantage (composeHetFamily ρ (singleSlotProto π₀ fun e => φ e.succ))
      (composeHetFamily ρ φ) (dummyAdversary n _ _)
      (singleSlotSimAt In Out NetQ NetR S₀) C Z κ z ≤ ε := by
  obtain ⟨NQ₀, TQ, rfl⟩ := exists_eq_finCases NQ₂
  obtain ⟨NR₀, TR, rfl⟩ := exists_eq_finCases NR₂
  obtain ⟨φ₀, tail, rfl⟩ : ∃ a b, φ = singleSlotProto (TailNQ := TQ) (TailNR := TR) a b :=
    ⟨φ 0, fun e => φ e.succ, funext (Fin.cases rfl fun _ => rfl)⟩
  exact (advantage_composeHetFamily_singleSlot_le ρ π₀ φ₀ tail S₀ C Z κ z).trans (hε _)

end SingleSlotSim

/-! ### Part B: Uniform strict-PPT closure for `singleSlotSim` -/

section SingleSlotSimPPT

variable {m n : ℕ}

private theorem decodeQuery_sum_hetMultiNet {In Out NetQ NetR : Type}
    {SubQ SubR : Fin (m + 1) → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subNet : (j : Fin (m + 1)) → WordPort (SubQ j) (SubR j)) (w : List Bool) :
    (WordPort.sum party (WordPort.hetMultiNet net subNet)).queryDecoder.decode w =
      if w.headD false then
        if w.tail.headD false then
          let j := (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail)
          .inr (.sub j ((subNet j).queryDecoder.decode (dropDelimited w.tail.tail)))
        else .inr (.outer (net.queryDecoder.decode w.tail.tail))
      else .inl (party.queryDecoder.decode w.tail) := by
  dsimp only [WordPort.sum, Decoder.sum, WordPort.hetMultiNet, WordPort.ofEquiv, Decoder.map,
    Decoder.mapEquiv]
  cases w.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases w.tail.headD false <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_pos, ↓reduceDIte] <;> rfl

/-- Decoding a word as a reply on the routed port of a heterogeneous composition: the two leading
bits select the party port, the outer network, or a session, whose index is framed. -/
theorem decodeReply_sum_hetMultiNet {In Out NetQ NetR : Type}
    {SubQ SubR : Fin (m + 1) → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subNet : (j : Fin (m + 1)) → WordPort (SubQ j) (SubR j)) (w : List Bool) :
    (WordPort.sum party (WordPort.hetMultiNet net subNet)).replyDecoder.decode w =
      if w.headD false then
        if w.tail.headD false then
          let j := (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail)
          .inr (.inr ⟨j, (subNet j).replyDecoder.decode (dropDelimited w.tail.tail)⟩)
        else .inr (.inl (net.replyDecoder.decode w.tail.tail))
      else .inl (party.replyDecoder.decode w.tail) := by
  dsimp only [WordPort.sum, Decoder.sum, WordPort.hetMultiNet, WordPort.ofEquiv, Decoder.map,
    Decoder.mapEquiv]
  cases w.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases w.tail.headD false <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_pos, ↓reduceDIte] <;> rfl

private noncomputable def singleSlotSub0ReplyWord (m : ℕ) (c₀ w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false &&
      ((Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) == (0 : Fin (m + 1))) then
    dropDelimited w.tail.tail
  else false :: c₀

private noncomputable def singleSlotSub0PortMap {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₂₀ : WordPort NQ₂₀ NR₂₀) (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)) :
    WordInterface.PortMap (WordInterface.net (WordPort.sum (subParty 0) back₂₀))
      (WordInterface.net (WordPort.sum party (WordPort.hetMultiNet net fun j =>
        WordPort.sum (subParty j) (singleSlotPort back₂₀ tailBack j)))) where
  queryMap q₀ := .inr (.sub 0 q₀)
  replyBack _ := singleSlotSub0ReplyBack
  channelMap _ := ()
  wordMap _ w := true :: true :: encProd (encFinite (Fin (m + 1))) encBits ((0 : Fin (m + 1)), w)
  replyMap _ w := singleSlotSub0ReplyWord m ((subParty 0).reply none) w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ w := by
    let subNet := fun j => WordPort.sum (subParty j) (singleSlotPort back₂₀ tailBack j)
    change (WordPort.sum (subParty 0) back₂₀).replyDecoder.decode _ =
      singleSlotSub0ReplyBack ((party.sum (net.hetMultiNet subNet)).replyDecoder.decode w)
    rw [decodeReply_sum_hetMultiNet party net subNet w]
    have hnone : (WordPort.sum (subParty 0) back₂₀).replyDecoder.decode
        (false :: (subParty 0).reply none) = .inl none :=
      (WordPort.sum (subParty 0) back₂₀).replyDecoder.decode_enc (.inl none)
    dsimp only [singleSlotSub0ReplyWord]
    cases w.headD false <;> cases w.tail.headD false <;> simp only [Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, singleSlotSub0ReplyBack,
      hetReplyPkg, hnone]
    cases (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) using Fin.cases with
    | zero => rfl
    | succ e =>
      simp only [beq_false_of_ne (Fin.succ_ne_zero e), Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, hnone, Fin.succ_ne_zero, ↓reduceDIte]
      rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by
    unfold singleSlotSub0ReplyWord
    realize_ppt

private theorem singleSlotSub0PortMap_reply_fit {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₂₀ : WordPort NQ₂₀ NR₂₀) (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
    (b : ℕ) (c : Unit) (w : List Bool) :
    ((singleSlotSub0PortMap party net subParty back₂₀ tailBack).replyMap c (List.take b w)).length ≤
      b + ((subParty 0).reply none).length + 1 := by
  dsimp only [singleSlotSub0PortMap, singleSlotSub0ReplyWord]
  split_ifs
  · have := List.length_take_le b w
    have := Cslib.Encoding.length_dropDelimited_le (List.take b w).tail.tail
    simp only [List.length_tail] at *
    omega
  · simp

private noncomputable def ssOtherReplyWord (m : ℕ) (c₀ : List Bool)
    (miss : Fin (m + 1) → List Bool) (w u : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false then
    let j := (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail)
    if u.headD false && u.tail.headD false &&
        ((Decoder.finite (Fin (m + 1))).decode (undelimit u.tail.tail) == j)
    then u else miss j
  else if u.headD false then if u.tail.headD false then false :: c₀ else u else u

section

variable {In Out NetQ NetR : Type} {SubIn SubOut : Fin (m + 1) → Type}
  {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
  (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂₀ : WordPort NQ₂₀ NR₂₀)
  (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))

private theorem non0ReplyWord_eq (e : Fin m)
    (r : RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) ×
      RoutedNetR (SubOut i) (Fin.cases NR₂₀ TailNR i)))) :
    let u := (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₂₀ tailBack j))).reply r
    (if u.headD false && u.tail.headD false &&
        ((Decoder.finite (Fin (m + 1))).decode (undelimit u.tail.tail) == e.succ) then
      u else true :: true :: encProd (encFinite (Fin (m + 1))) encBits
        (e.succ, false :: (subParty e.succ).reply none)) =
      (party.sum (net.hetMultiNet fun j => (subParty j).sum
        (singleSlotPort back₁₀ tailBack j))).reply (hetNon0Reply (NR₁₀ := NR₁₀) e r) := by
  rcases r with _ | (_ | ⟨j, rj⟩)
  · rfl
  · rfl
  · have hdec := (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₂₀ tailBack j))).replyDecoder.decode_enc
        (.inr (.inr ⟨j, rj⟩))
    rw [decodeReply_sum_hetMultiNet] at hdec
    have hj := congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj hdec))
    dsimp only at hj ⊢
    rw [hj]
    by_cases hje : j = e.succ
    · subst hje
      simp only [beq_self_eq_true, hetNon0Reply, hetReplyPkg, ↓reduceDIte]
      rfl
    · simp only [beq_false_of_ne hje, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        hetNon0Reply, hetReplyPkg, hje, ↓reduceDIte]
      rfl

/- Checked off-index reply boundary on `ssOtherReplyWord` (via `non0ReplyWord_eq`): at two distinct
tail sessions `(0 : Fin 2).succ` and `(1 : Fin 2).succ`, a matching reply is preserved and differs
from the fallback, while an off-index reply collapses to the silent encoded `none` fallback. -/
private example :
    let p : WordPort (Fin 1 × List Bool) (Option (List Bool)) :=
      WordPort.ofDecoder ((Decoder.finite (Fin 1)).pair Decoder.bits) Decoder.bits.option
    let b : WordPort (List Bool) (List Bool) := WordPort.ofDecoder Decoder.bits Decoder.bits
    let net := p.sum (b.hetMultiNet fun j : Fin 3 =>
      p.sum (singleSlotPort (m := 2) b (fun _ => b) j))
    let miss : Fin 3 → List Bool := fun j =>
      true :: true :: encProd (encFinite (Fin 3)) encBits (j, false :: p.reply none)
    let w := net.query (.inr (.sub (0 : Fin 2).succ (.inr [])))
    let rMatch : RoutedNetR (List Bool) (List Bool ⊕ ((i : Fin 3) ×
        RoutedNetR (List Bool) (Fin.cases (List Bool) (fun _ : Fin 2 => List Bool) i))) :=
      .inr (.inr ⟨(0 : Fin 2).succ, .inr [true]⟩)
    let rMiss : RoutedNetR (List Bool) (List Bool ⊕ ((i : Fin 3) ×
        RoutedNetR (List Bool) (Fin.cases (List Bool) (fun _ : Fin 2 => List Bool) i))) :=
      .inr (.inr ⟨(1 : Fin 2).succ, .inr [true]⟩)
    ssOtherReplyWord 2 (p.reply none) miss w (net.reply rMatch) = net.reply rMatch ∧
      net.reply rMatch ≠ miss (0 : Fin 2).succ ∧
      ssOtherReplyWord 2 (p.reply none) miss w (net.reply rMiss) = miss (0 : Fin 2).succ ∧
      miss (0 : Fin 2).succ ≠ net.reply rMiss := by
  intro p b net miss w rMatch rMiss
  have hj : (Decoder.finite (Fin 3)).decode (undelimit w.tail.tail) = (0 : Fin 2).succ := by
    change (Decoder.finite (Fin 3)).decode
      (undelimit (delimit (encFinite (Fin 3) (0 : Fin 2).succ) ++ _)) = _
    rw [undelimit_delimit_append, (Decoder.finite (Fin 3)).decode_enc]
  have hm := non0ReplyWord_eq p b (fun _ => p) b b (fun _ => b) (0 : Fin 2) rMatch
  have hx := non0ReplyWord_eq p b (fun _ => p) b b (fun _ => b) (0 : Fin 2) rMiss
  have hrm : hetNon0Reply (Out := List Bool) (NetR := List Bool) (SubOut := fun _ => List Bool)
      (NR₁₀ := List Bool) (NR₂₀ := List Bool) (TailNR := fun _ => List Bool) (0 : Fin 2) rMatch =
      rMatch := by
    simp only [hetNon0Reply, hetReplyPkg, rMatch, ↓reduceDIte]
  have hrx : hetNon0Reply (Out := List Bool) (NetR := List Bool) (SubOut := fun _ => List Bool)
      (NR₁₀ := List Bool) (NR₂₀ := List Bool) (TailNR := fun _ => List Bool) (0 : Fin 2) rMiss =
      .inr (.inr ⟨(0 : Fin 2).succ, .inl none⟩) := by
    simp only [hetNon0Reply, hetReplyPkg, rMiss, show (1 : Fin 2).succ ≠ (0 : Fin 2).succ by decide,
      ↓reduceDIte]
  dsimp only [ssOtherReplyWord]
  have hw1 : w.headD false = true := rfl
  have hw2 : w.tail.headD false = true := rfl
  rw [hw1, hw2, hj]
  have hinj := net.replyDecoder.decode_enc
  refine ⟨by simpa only [Bool.true_and, ↓reduceIte, hrm] using hm, fun h => ?_, ?_, fun h => ?_⟩
  · have hd := congrArg net.replyDecoder.decode h
    change _ = net.replyDecoder.decode (net.reply (.inr (.inr ⟨(0 : Fin 2).succ, .inl none⟩))) at hd
    rw [hinj, hinj] at hd
    dsimp only [rMatch] at hd
    cases hd
  · simp only [Bool.true_and, ↓reduceIte]
    rw [hrx] at hx
    exact hx
  · have hd := congrArg net.replyDecoder.decode h
    change net.replyDecoder.decode (net.reply (.inr (.inr ⟨(0 : Fin 2).succ, .inl none⟩))) = _ at hd
    rw [hinj, hinj] at hd
    exact (by decide : (0 : Fin 2).succ ≠ (1 : Fin 2).succ)
      (congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj hd)))

private theorem wordHandle_singleSlotSim_sub0
    {S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀}
    (codec : ∀ κ C, WordCodec (S₀ κ C).State) (p : PPTParam n) (w state : List Bool)
    (h1 : w.headD false = true) (h2 : w.tail.headD false = true)
    (hj0 : (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) = (0 : Fin (m + 1))) :
    let iK := WordInterface.net (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₂₀ tailBack j)))
    let iE := WordInterface.net (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₁₀ tailBack j)))
    let iSub₀ := WordInterface.net ((subParty 0).sum back₁₀)
    wordHandle (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀)
        iK iE codec p ((), w) state =
      (fun out => (true :: true :: encProd (encFinite (Fin (m + 1))) encBits
          ((0 : Fin (m + 1)), out.1), out.2)) <$>
        ((fun res : RoutedNetR (SubOut 0) NR₁₀ × (S₀ p.secParam p.corrupted).State =>
            (iSub₀.reply (iSub₀.decodeQuery () (dropDelimited w.tail.tail)) res.1,
              (codec p.secParam p.corrupted).enc res.2)) <$>
          ProbOracleComp.lowerWith iK p.replyBound ((singleSlotSub0PortMap party net subParty back₂₀
            tailBack).adapt (((S₀ p.secParam p.corrupted).handle (iSub₀.decodeQuery ()
              (dropDelimited w.tail.tail))).run
                ((codec p.secParam p.corrupted).decode state)))) := by
  intro iK iE iSub₀
  have hq : iE.decodeQuery () w = .inr (.sub 0
      (((subParty 0).sum back₁₀).queryDecoder.decode (dropDelimited w.tail.tail))) := by
    change (party.sum (net.hetMultiNet _)).queryDecoder.decode w = _
    rw [decodeQuery_sum_hetMultiNet, h1, h2, hj0]
    rfl
  have hadapt : ∀ {α : Type} (prog : ProbOracleComp (netSpec (RoutedNetQ n (SubIn 0) NQ₂₀)
      (RoutedNetR (SubOut 0) NR₂₀)) α),
      (singleSlotSub0PortMap party net subParty back₂₀ tailBack).adapt prog =
        singleSlotLiftSub0 prog := fun prog => by
    rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => rfl)
  dsimp only [wordHandle]
  rw [hq]
  refine (congrArg (_ <$> ·) ((congrArg (ProbOracleComp.lowerWith iK p.replyBound)
    ((hadapt _).symm.trans (ProbOracleComp.simulate_map _ _ _))).trans
    (ProbOracleComp.simulate_map _ _ _))).trans ((Functor.map_map _ _ _).trans ?_)
  symm
  exact Functor.map_map _ _ _

private theorem wordHandle_singleSlotSim_fwd
    {S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀}
    (subNet₁ : (j : Fin (m + 1)) →
      WordPort (HNQ m n SubIn NQ₁₀ TailNQ j) (HNR m SubOut NR₁₀ TailNR j))
    (subNet₂ : (j : Fin (m + 1)) →
      WordPort (HNQ m n SubIn NQ₂₀ TailNQ j) (HNR m SubOut NR₂₀ TailNR j))
    (codec : ∀ κ C, WordCodec (S₀ κ C).State) (p : PPTParam n) (w state : List Bool)
    {qE : RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₁₀ TailNQ))}
    {qK : RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₂₀ TailNQ))}
    {g : RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × HNR m SubOut NR₂₀ TailNR i)) →
      RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × HNR m SubOut NR₁₀ TailNR i))}
    {f : List Bool → List Bool}
    (hqE : (WordInterface.net (party.sum (net.hetMultiNet subNet₁))).decodeQuery () w = qE)
    (hqK : (WordInterface.net (party.sum (net.hetMultiNet subNet₂))).decodeQuery () w = qK)
    (hsim : ((singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ p.secParam
        p.corrupted).handle qE).run ((codec p.secParam p.corrupted).decode state) =
      (fun r => (g r, (codec p.secParam p.corrupted).decode state)) <$> ProbOracleComp.query qK)
    (hrep : ∀ r, (party.sum (net.hetMultiNet subNet₁)).reply (g r) =
      f ((party.sum (net.hetMultiNet subNet₂)).reply r)) :
    let iK := WordInterface.net (party.sum (net.hetMultiNet subNet₂))
    let iE := WordInterface.net (party.sum (net.hetMultiNet subNet₁))
    wordHandle (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀)
        iK iE codec p ((), w) state =
      (fun res => (f res.1, res.2)) <$> ((fun r => (iK.reply (iK.decodeQuery () w) r,
        (codec p.secParam p.corrupted).enc ((codec p.secParam p.corrupted).decode state))) <$>
          ProbOracleComp.lowerWith iK p.replyBound (ProbOracleComp.query
            (iK.decodeQuery () w))) := by
  intro iK iE
  dsimp only [wordHandle]
  rw [hqE, (congrArg (_ <$> ·) ((congrArg (ProbOracleComp.lowerWith iK p.replyBound) hsim).trans
    (ProbOracleComp.simulate_map _ _ _))).trans (Functor.map_map _ _ _), hqK, Functor.map_map]
  exact congrArg (· <$> _) (funext fun r => Prod.ext (hrep r) rfl)

private theorem wordHandle_singleSlotSim_other
    {S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀}
    (codec : ∀ κ C, WordCodec (S₀ κ C).State) (p : PPTParam n) (w state : List Bool)
    (hnot0 : (w.headD false && w.tail.headD false && ((Decoder.finite (Fin (m + 1))).decode
      (undelimit w.tail.tail) == (0 : Fin (m + 1)))) = false) :
    let iK := WordInterface.net (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₂₀ tailBack j)))
    let iE := WordInterface.net (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₁₀ tailBack j)))
    wordHandle (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀)
        iK iE codec p ((), w) state =
      (fun res => (ssOtherReplyWord m (party.reply none) (fun j => true :: true ::
          encProd (encFinite (Fin (m + 1))) encBits (j, false :: (subParty j).reply none)) w res.1,
          res.2)) <$>
        ((fun r => (iK.reply (iK.decodeQuery () w) r,
            (codec p.secParam p.corrupted).enc ((codec p.secParam p.corrupted).decode state))) <$>
          ProbOracleComp.lowerWith iK p.replyBound (ProbOracleComp.query
            (iK.decodeQuery () w))) := by
  let subNet₁ := fun j => (subParty j).sum (singleSlotPort back₁₀ tailBack j)
  let subNet₂ := fun j => (subParty j).sum (singleSlotPort back₂₀ tailBack j)
  by_cases h12 : (w.headD false && w.tail.headD false) = true
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
    cases hj : (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) using Fin.cases with
    | zero =>
      rw [h1, h2, hj] at hnot0
      cases hnot0
    | succ e =>
      have hsub : ∀ {SubQ SubR : Fin (m + 1) → Type}
          (sn : (j : Fin (m + 1)) → WordPort (SubQ j) (SubR j)),
          (party.sum (net.hetMultiNet sn)).queryDecoder.decode w =
            .inr (.sub e.succ ((sn e.succ).queryDecoder.decode (dropDelimited w.tail.tail))) :=
        fun sn => by
          rw [decodeQuery_sum_hetMultiNet, h1, h2, hj]
          rfl
      exact wordHandle_singleSlotSim_fwd party net subNet₁ subNet₂ codec p w state
        (hsub subNet₁) (hsub subNet₂) rfl fun r => by
          dsimp only [ssOtherReplyWord]
          rw [h1, h2, hj]
          simp only [Bool.true_and, ↓reduceIte]
          exact (non0ReplyWord_eq party net subParty back₁₀ back₂₀ tailBack e r).symm
  · have hout := fun {SubQ SubR : Fin (m + 1) → Type}
        (sn : (j : Fin (m + 1)) → WordPort (SubQ j) (SubR j)) =>
      (decodeQuery_sum_hetMultiNet party net sn w).trans
        (show _ = if w.headD false then .inr (.outer (net.queryDecoder.decode w.tail.tail))
          else .inl (party.queryDecoder.decode w.tail) by
            cases h1 : w.headD false <;> cases h2 : w.tail.headD false <;>
              simp_all only [Bool.and_self, not_true_eq_false, Bool.false_eq_true, ↓reduceIte])
    exact wordHandle_singleSlotSim_fwd party net subNet₁ subNet₂ codec p w state (hout subNet₁)
      (hout subNet₂) (by cases w.headD false <;> rfl) fun r => by
        simp only [ssOtherReplyWord, h12, Bool.false_eq_true, ↓reduceIte]
        rcases r with _ | (_ | ⟨_, _⟩) <;> rfl

end

/-- Lift a `PPTCertificate` for `S₀` through `singleSlotSim` over
`party.sum (net.hetMultiNet _)`. -/
noncomputable def PPTCertificate.singleSlotSim {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    {S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂₀ : WordPort NQ₂₀ NR₂₀)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
    (cert₀ : PPTCertificate S₀ (WordInterface.net ((subParty 0).sum back₂₀))
      (WordInterface.net ((subParty 0).sum back₁₀))) :
    PPTCertificate (singleSlotSim In Out NetQ NetR S₀) (WordInterface.net (party.sum
      (net.hetMultiNet fun j => (subParty j).sum (singleSlotPort back₂₀ tailBack j))))
      (WordInterface.net (party.sum (net.hetMultiNet fun j =>
        (subParty j).sum (singleSlotPort back₁₀ tailBack j)))) :=
  let iK := WordInterface.net (party.sum (net.hetMultiNet fun j =>
    (subParty j).sum (singleSlotPort back₂₀ tailBack j)))
  let iE := WordInterface.net (party.sum (net.hetMultiNet fun j =>
    (subParty j).sum (singleSlotPort back₁₀ tailBack j)))
  let c₀ := ((subParty 0).reply none).length + 1
  let isSub0 := fun w : List Bool => w.headD false && w.tail.headD false &&
    ((Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) == (0 : Fin (m + 1)))
  let g := fun (p : PPTParam n) (w : List Bool) =>
    cert₀.growth ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ (dropDelimited w.tail.tail)
  let hsub0 := (CertifiedStep.adapt (chOut := Unit) cert₀
    (singleSlotSub0PortMap party net subParty back₂₀ tailBack)
    (fun p => ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩) (by fun_prop) (fun _ => rfl)
    (fun _ => rfl) (fun p => singleSlotSub0PortMap_reply_fit party net subParty back₂₀ tailBack
      p.replyBound) () (fun w => dropDelimited w.tail.tail) (by realize_ppt)
    fun _ _ => le_rfl).mapReply (fun _ u => true :: true ::
      encProd (encFinite (Fin (m + 1))) encBits ((0 : Fin (m + 1)), u)) (by realize_ppt)
  let miss : Fin (m + 1) → List Bool := fun j =>
    true :: true :: encProd (encFinite (Fin (m + 1))) encBits (j, false :: (subParty j).reply none)
  have hmiss : ComputableInPolyTime miss (encFinite (Fin (m + 1))) encBits :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Fin (m + 1))) (tag := _root_.id)
      (branch := fun j _ => miss j) (by realize_ppt) fun _ => .const _
  let hother := (CertifiedStep.forward (chOut := Unit) cert₀ iK (g := g) () id
    (by realize_ppt)).mapReply (ssOtherReplyWord m (party.reply none) miss)
    (by realize_ppt [ssOtherReplyWord])
  let hstep : CertifiedStep cert₀ iK g (fun p ch w s =>
      wordHandle (UC.singleSlotSim In Out NetQ NetR S₀) iK iE cert₀.codec p (ch, w) s) :=
    (CertifiedStep.cond (fun _ w => isSub0 w) (by realize_ppt [isSub0]) hsub0 hother).congr
      fun p _ w state => by
        by_cases hc : isSub0 w = true
        · obtain ⟨⟨hc1, hc2⟩, hc3⟩ := (by
            simpa only [isSub0, Bool.and_eq_true, beq_iff_eq] using hc :
              (w.headD false = true ∧ w.tail.headD false = true) ∧
                (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) = 0)
          simp only [hc, ↓reduceIte]
          exact wordHandle_singleSlotSim_sub0 party net subParty back₁₀ back₂₀ tailBack cert₀.codec
            p w state hc1 hc2 hc3
        · have hc' : isSub0 w = false := Bool.eq_false_of_ne_true hc
          simp only [hc', Bool.false_eq_true, ↓reduceIte]
          exact wordHandle_singleSlotSim_other party net subParty back₁₀ back₂₀ tailBack cert₀.codec
            p w state hc'
  let hshift : ComputableInPolyTime (fun x : PPTParam n × List Bool => ((⟨x.1.secParam,
      x.1.replyBound + c₀, x.1.corrupted⟩ : PPTParam n), dropDelimited x.2.tail.tail))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) :=
    ComputableInPolyTime.prod (by fun_prop) (by realize_ppt)
  ⟨cert₀.codec, cert₀.init, hstep.ppt, cert₀.normalize, g,
    cert₀.growth_poly.comp hshift.polyBounded_length, fun p req => hstep.preserve p req.1 req.2⟩

/-- Preserves `Adversary.IsPPT` under single-slot lifting `singleSlotSim`. -/
theorem Adversary.IsPPT.singleSlotSim {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    {S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂₀ : WordPort NQ₂₀ NR₂₀)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
    (hS₀ : S₀.IsPPT ((subParty 0).sum back₂₀) ((subParty 0).sum back₁₀)) :
    (UC.singleSlotSim In Out NetQ NetR S₀).IsPPT
      (party.sum (net.hetMultiNet fun j => (subParty j).sum (singleSlotPort back₂₀ tailBack j)))
      (party.sum (net.hetMultiNet fun j => (subParty j).sum (singleSlotPort back₁₀ tailBack j))) :=
  let ⟨cert₀⟩ := hS₀
  ⟨cert₀.singleSlotSim party net subParty back₁₀ back₂₀ tailBack⟩

/-- `singleSlotSim` preserves `SteadyAdversaryAdmissible`: the lifted growth bound is that of `S₀`
at a shifted reply bound, and lifting lengthens each session-`0` request by a constant factor. -/
theorem SteadyAdversaryAdmissible.singleSlotSim {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    {S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂₀ : WordPort NQ₂₀ NR₂₀)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
    (hS₀ : SteadyAdversaryAdmissible ((subParty 0).sum back₂₀) ((subParty 0).sum back₁₀) S₀) :
    SteadyAdversaryAdmissible
      (party.sum (net.hetMultiNet fun j => (subParty j).sum (singleSlotPort back₂₀ tailBack j)))
      (party.sum (net.hetMultiNet fun j => (subParty j).sum (singleSlotPort back₁₀ tailBack j)))
      (UC.singleSlotSim In Out NetQ NetR S₀) := by
  obtain ⟨⟨cert₀, hsteady⟩, budget, hbudget, hsends⟩ := hS₀
  let portK := party.sum (net.hetMultiNet fun j =>
    (subParty j).sum (singleSlotPort back₂₀ tailBack j))
  let K := 2 * (encFinite (Fin (m + 1)) 0).length + 4
  refine ⟨⟨cert₀.singleSlotSim party net subParty back₁₀ back₂₀ tailBack, fun p b w =>
    hsteady ⟨p.secParam, p.replyBound + (((subParty 0).reply none).length + 1), p.corrupted⟩ _ _⟩,
    fun p w => budget p (dropDelimited w.tail.tail) * K +
      ((portK.query (portK.queryDecoder.decode w)).length + 1), ?_, fun p w s => ?_⟩
  · have _ := portK.queryDecoder.computableInPolyTime
    realize_ppt
  have hfwd {β : Type}
      (f : RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × HNR m SubOut NR₂₀ TailNR i)) → β)
      (q : RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₂₀ TailNQ)))
      (hq : portK.queryDecoder.decode w = q) :
      OracleComp.IsCostBounded (WordInterface.net portK).requestCost
        (f <$> ProbOracleComp.query (spec := netSpec
          (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₂₀ TailNQ)))
          (RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × HNR m SubOut NR₂₀ TailNR i)))) q)
        (budget p (dropDelimited w.tail.tail) * K +
          ((portK.query (portK.queryDecoder.decode w)).length + 1)) := by
    subst hq
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.mono ?_ (Nat.le_add_left _ _))
    exact OracleComp.IsCostBounded.query (cost := (WordInterface.net portK).requestCost) (Sum.inr _)
  rw [decodeQuery_sum_hetMultiNet]
  have hK := decodeQuery_sum_hetMultiNet party net
    (fun j => (subParty j).sum (singleSlotPort back₂₀ tailBack j)) w
  cases h1 : w.headD false <;> cases h2 : w.tail.headD false <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hK ⊢
  · exact hfwd _ _ hK
  · exact hfwd _ _ hK
  · exact hfwd _ _ hK
  cases hj : (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) using Fin.cases with
  | succ e =>
    rw [hj] at hK
    exact hfwd _ _ hK
  | zero =>
    refine OracleComp.IsCostBounded.mono ?_ (Nat.le_add_right _ _)
    refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (hsends p (dropDelimited w.tail.tail) s)).mul_of_le (c := K)
        (cost' := Sum.elim (fun _ => 0) fun q => (portK.query (.inr (.sub 0 q))).length + 1)
        fun q => ?_).interpret fun
          | .inl _ => .query _
          | .inr q => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
    rcases q with _ | q
    · exact Nat.zero_le _
    · change (true :: true :: encProd (encFinite (Fin (m + 1))) encBits
        ((0 : Fin (m + 1)), ((subParty 0).sum back₂₀).query q)).length + 1 ≤
          ((((subParty 0).sum back₂₀).query q).length + 1) * K
      have hlen : (true :: true :: encProd (encFinite (Fin (m + 1))) encBits
          ((0 : Fin (m + 1)), ((subParty 0).sum back₂₀).query q)).length + 1 =
          (((subParty 0).sum back₂₀).query q).length + K := by
        enc_len [K]
      rw [hlen, Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) K

/-- `singleSlotSimAt` preserves `SteadyAdversaryAdmissible` for arbitrary backdoor-port families
`back₂` over `Fin (m + 1)`. -/
theorem SteadyAdversaryAdmissible.singleSlotSimAt {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₂ NR₂ : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ : Type}
    {S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) (NQ₂ 0)) (RoutedNetR (SubOut 0) (NR₂ 0))}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂ : (j : Fin (m + 1)) → WordPort (NQ₂ j) (NR₂ j))
    (hS₀ : SteadyAdversaryAdmissible ((subParty 0).sum (back₂ 0)) ((subParty 0).sum back₁₀) S₀) :
    SteadyAdversaryAdmissible
      (party.sum (net.hetMultiNet fun j => (subParty j).sum (back₂ j)))
      (party.sum (net.hetMultiNet fun j =>
        (subParty j).sum (singleSlotPort back₁₀ (fun e => back₂ e.succ) j)))
      (UC.singleSlotSimAt In Out NetQ NetR S₀) := by
  obtain ⟨NQ₀, TQ, rfl⟩ := exists_eq_finCases NQ₂
  obtain ⟨NR₀, TR, rfl⟩ := exists_eq_finCases NR₂
  obtain ⟨b₀, tb, rfl⟩ : ∃ a b, back₂ = singleSlotPort (TailNQ := TQ) (TailNR := TR) a b :=
    ⟨back₂ 0, fun e => back₂ e.succ, funext (Fin.cases rfl fun _ => rfl)⟩
  exact hS₀.singleSlotSim party net subParty back₁₀ b₀ tb

end SingleSlotSimPPT

/-! ### Part C: Steady heterogeneous strict-PPT composition -/

section ComposePPT

variable {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}

/-- A steady hybrid protocol whose request cost per activation is at most a polynomial-time
`budget`, composed with arbitrary strict-PPT session protocols (for every arity `m : ℕ`,
including `m = 0`), is strict PPT. -/
theorem composeHetFamily_isPPT_of_steady
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    {back : (j : Fin m) → WordPort (NQ j) (NR j)}
    (hsubParty : ∀ j, ComputableInPolyTime (fun w => ((subParty j).queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (certρ :
      PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (steadyρ : ∀ p b w, certρ.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ certρ.growth p w)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ p (req : (WordInterface.protocol party net).Channel × List Bool) s,
      OracleComp.IsCostBounded (hetMultiPartyInterface subParty).requestCost
        (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s)
        (budget p req.2))
    (hσ : ∀ j, (σ j).IsPPT (subParty j) (back j)) :
    (composeHetFamily ρ σ).IsPPT party
      (net.hetMultiNet fun j => (subParty j).sum (back j)) := by
  let subNet := fun j => (subParty j).sum (back j)
  let compNet := net.hetMultiNet subNet
  have hq := compNet.queryDecoder.computableInPolyTime.encoding_comp
  exact (certρ.hetMultiHybridWrap subNet).isPPT_comp_of_steady_cost
    ⟨parFinDepCert fun j => (hσ j).some.routeCorrupt (hsubParty j)⟩
    (fun p b w => by
      simpa only [PPTCertificate.hetMultiHybridWrap_growth] using
        Nat.add_le_add (Nat.add_le_add (steadyρ _ _ _) (steadyρ _ _ _)) (steadyρ _ _ _))
    (fun p w => budget p w + budget p w.tail + budget p [] +
      ((compNet.query (compNet.queryDecoder.decode w)).length + 1)) (by realize_ppt)
    fun p req s => isCostBounded_pkgMultiHybridWrap_hetMultiNet party net subParty subNet
      (ρ p.secParam p.corrupted) _ req s
      (fun _ => (sends p (.inl (), req.2) s).mono
        (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)))
      (fun nq _ hnq => by
        obtain rfl | ⟨_, rfl⟩ := hnq
        · exact (sends p (.inr (), req.2.tail) s).mono
            (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
        · exact (sends p (.inr (), []) s).mono
            ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
      (Nat.le_add_left _ _)

end ComposePPT

end Cslib.Crypto.Protocols.UC

end
