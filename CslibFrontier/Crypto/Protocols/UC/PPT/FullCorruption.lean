/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.RealizePPT

/-!
# Simulation When Every Party Is Corrupted

When the static corruption set is `Finset.univ`, no party of the ideal functionality is honest, so
a simulator may ignore the functionality and run the real protocol by itself. This file packages
that standard argument for an arbitrary protocol `π`: `localSim π` runs `π` behind the corruption
router, and `fullCorruptionSim π S` uses it when every party is corrupted and the given simulator
`S` otherwise. A construction whose own simulator `S` needs an honest party therefore gets a
simulator for every corruption set, exactly and with a uniform strict-PPT certificate whenever `π`
and `S` have one.

The statements are original library plumbing for static corruption and the pull-based execution
model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`; no cited theorem is formalized.

## Main definitions

* `Cslib.Crypto.Protocols.UC.localSim`: the simulator that runs the protocol locally.
* `Cslib.Crypto.Protocols.UC.fullCorruptionSim`: `localSim` when every party is corrupted, and a
  given simulator otherwise.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_localSim_univ`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fullCorruptionSim_univ`: exact simulation at `Finset.univ`
  against any second protocol.
* `Cslib.Crypto.Protocols.UC.exec_fullCorruptionSim_of_ne`: nothing changes elsewhere.
* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.ite_corrupted`: choosing between two uniform
  strict-PPT machine families by a decidable predicate of the corruption set is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.Protocol.IsPPT.localSim`,
  `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.fullCorruptionSim`: strict-PPT certificates.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background on simulation against
  static corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

section Simulator

variable {n : ℕ} {In Out NetQ NetR NetQ₂ NetR₂ : Type}

/-- The simulator that ignores the ideal network and runs `π` behind `corruptRouter` by itself,
drawing the coins of `π` privately. -/
@[expose] def localSim (π : Protocol n In Out NetQ NetR) :
    Adversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) NetQ₂ NetR₂ := fun κ C => {
  State := (π κ C).State
  init := (π κ C).init
  handle := fun q s => ProbOracleComp.sample
    (Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inr q)).run s)) }

/-- The simulator that is `localSim π` when every party is corrupted and `S` otherwise. -/
@[expose] def fullCorruptionSim (π : Protocol n In Out NetQ NetR)
    (S : Adversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) NetQ₂ NetR₂) :
    Adversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) NetQ₂ NetR₂ := fun κ C =>
  if C = Finset.univ then localSim π κ C else S κ C

/-- When every party is corrupted, `localSim π` simulates the dummy adversary against `π` exactly,
over any protocol `φ`: the router blocks every honest activation, so `φ` is never used. -/
theorem eval_exec_localSim_univ (π : Protocol n In Out NetQ NetR)
    (φ : Protocol n In Out NetQ₂ NetR₂)
    (Z : Environment n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
    (κ : ℕ) (z : List Bool) :
    (exec π (dummyAdversary n _ _) Finset.univ Z κ z).eval =
      (exec φ (localSim π) Finset.univ Z κ z).eval := by
  rw [exec_dummyAdversary]
  let S : Adversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)
    (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) := localSim π
  refine Machine.eval_run_eq_of_kernel (corruptRouter Finset.univ (π κ Finset.univ))
    (execMachine φ S κ Finset.univ) (fun _ => True) (fun s => PMF.pure s.1)
    (fun q s _ => ?_) (fun _ _ _ _ _ => trivial) ?_ (fun _ _ => trivial) (Z κ z)
  · rcases s with ⟨sA, sP⟩
    refine (PMF.pure_bind _ _).trans ?_
    rcases q with ⟨i, x⟩ | a
    · rw [corruptRouter_handle_inl_of_mem _ _ (Finset.mem_univ i),
        execMachine_handle_inl_of_mem _ _ _ _ (Finset.mem_univ i)]
      exact ((PMF.pure_bind (none, (sA, sP)) _).trans (PMF.pure_map _ _)).symm
    · let p := ((corruptRouter Finset.univ (π κ Finset.univ)).handle (.inr a)).run sA
      have hrun : Machine.closeEval
          (((execMachine φ S κ Finset.univ).handle (.inr a)).run (sA, sP)) =
          (Machine.closeEval p).bind fun y => PMF.pure (y.1, (y.2, sP)) := by
        refine (congrArg Machine.closeEval (execMachine_handle_inr φ S κ _ a (sA, sP))).trans
          ((Machine.closeEval_map _ _).trans ?_)
        have h := closeEval_runFrom_liftNet_sample_bind
          (corruptRouter Finset.univ (φ κ Finset.univ)) (Machine.closeProgram p) pure sP
        rw [bind_pure] at h
        refine (congrArg (PMF.map _) h).trans ((PMF.map_bind _ _ _).trans ?_)
        exact congrArg (PMF.bind _) (funext fun y => PMF.pure_map _ _)
      refine Eq.trans ?_ (congrArg (PMF.bind · _) hrun).symm
      refine (PMF.bind_pure _).symm.trans (Eq.trans ?_ (PMF.bind_bind _ _ _).symm)
      exact congrArg (PMF.bind _) (funext fun y =>
        ((PMF.pure_bind (y.1, (y.2, sP)) _).trans (PMF.pure_map _ _)).symm)
  · have hfst {α β : Type} (p : PMF α) (q : PMF β) :
        q = (p.bind fun a => q.bind fun b => PMF.pure (b, a)).bind fun s => PMF.pure s.1 := by
      simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_pure, PMF.bind_const]
    refine (hfst (φ κ Finset.univ).init.eval (π κ Finset.univ).init.eval).trans
      (congrArg (PMF.bind · _) ?_)
    change _ = ((φ κ Finset.univ).init >>= fun sP => (π κ Finset.univ).init >>= fun sA =>
      pure (sA, sP)).eval
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]

/-- `eval_exec_localSim_univ` for `fullCorruptionSim π S`. -/
theorem eval_exec_fullCorruptionSim_univ (π : Protocol n In Out NetQ NetR)
    (φ : Protocol n In Out NetQ₂ NetR₂)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
    (Z : Environment n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
    (κ : ℕ) (z : List Bool) :
    (exec π (dummyAdversary n _ _) Finset.univ Z κ z).eval =
      (exec φ (fullCorruptionSim π S) Finset.univ Z κ z).eval := by
  rw [eval_exec_localSim_univ π φ]
  simp only [exec, execMachine, fullCorruptionSim, ↓reduceIte]

/-- If some party is honest, executing with `fullCorruptionSim π S` is executing with `S`. -/
theorem exec_fullCorruptionSim_of_ne (π : Protocol n In Out NetQ NetR)
    (φ : Protocol n In Out NetQ₂ NetR₂)
    (S : ExecAdversary n In Out NetQ₂ NetR₂ (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
    {C : Finset (Fin n)} (hC : C ≠ Finset.univ)
    (Z : Environment n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) :
    exec φ (fullCorruptionSim π S) C Z = exec φ S C Z := by
  funext κ z
  simp only [exec, execMachine, fullCorruptionSim, hC, ↓reduceIte]

end Simulator

section PPT

variable {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}

/-- Choosing between two uniform strict-PPT machine families by a decidable predicate of the static
corruption set gives a uniform strict-PPT family for fixed `n` (dispatching on `Finset (Fin n)` via
`ComputableInPolyTime.of_finite`, matching `encPPTParam`). The two families may have different state
types and codecs. -/
theorem Machine.IsPPTFamily.ite_corrupted {M₁ M₂ : ℕ → Finset (Fin n) → Machine I E}
    {iI : WordInterface I} {iE : WordInterface E} (P : Finset (Fin n) → Prop) [DecidablePred P]
    (h₁ : Machine.IsPPTFamily M₁ iI iE) (h₂ : Machine.IsPPTFamily M₂ iI iE) :
    Machine.IsPPTFamily (fun κ C => if P C then M₁ κ C else M₂ κ C) iI iE := by
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  let pair (κ : ℕ) (C : Finset (Fin n)) : Σ m : Machine I E, WordCodec m.State :=
    if P C then ⟨M₁ κ C, c₁.codec κ C⟩ else ⟨M₂ κ C, c₂.codec κ C⟩
  have hsel {β : Type} (F : (Σ m : Machine I E, WordCodec m.State) → β) (p : PPTParam n) :
      (if decide (P p.corrupted) then F ⟨M₁ p.secParam p.corrupted, c₁.codec _ _⟩
        else F ⟨M₂ p.secParam p.corrupted, c₂.codec _ _⟩) = F (pair p.secParam p.corrupted) := by
    simp only [decide_eq_true_eq, pair, apply_ite F]
  have hguard : ComputableInPolyTime (fun p : PPTParam n => decide (P p.corrupted))
      (encPPTParam n) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin n)))
      fun C => decide (P C)).comp (encPPTParam_corrupted_polyTime n .id')
  suffices h : Machine.IsPPTFamily (fun κ C => (pair κ C).1) iI iE by
    simpa only [pair, apply_ite Sigma.fst] using h
  refine ⟨{
    codec := fun κ C => (pair κ C).2
    init := (IsPPTOn.cond hguard c₁.init c₂.init).congr fun p =>
      congrArg ProbComp.eval (hsel (fun y => y.2.enc <$> y.1.init) p)
    handle := (IsOraclePPTOn.cond (condition := fun x => decide (P x.1.corrupted))
      (by realize_ppt [encHandlerCall]) c₁.handle c₂.handle).congr fun x _ oracle s =>
        congrArg (ProbOracleComp.runWith oracle · s) (hsel (fun y =>
          wordHandle (fun _ _ => y.1) iI iE (fun _ _ => y.2) x.1 x.2.1 x.2.2) x.1)
    normalize := ((hguard.comp (.fst _ _)).ite' c₁.normalize c₂.normalize).of_enc_eq fun x =>
      congrArg encBits (hsel (fun y => y.2.enc (y.2.decode x.2)) x.1).symm
    growth := fun p w => c₁.growth p w + c₂.growth p w
    growth_poly := by growth_poly [c₁.growth_poly, c₂.growth_poly]
    preserve := fun p req s r hr => ?_ }⟩
  let Grows (y : Σ m : Machine I E, WordCodec m.State) : Prop := ∀ s, ∀ r ∈ OracleComp.support
    (wordHandle (fun _ _ => y.1) iI iE (fun _ _ => y.2) p req (y.2.enc s)),
      r.2.length ≤ (y.2.enc s).length + (c₁.growth p req.2 + c₂.growth p req.2)
  have hgrows : Grows (pair p.secParam p.corrupted) := by
    dsimp only [pair]
    split_ifs
    · exact fun s r hr => (c₁.preserve p req s r hr).trans
        (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    · exact fun s r hr => (c₂.preserve p req s r hr).trans
        (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  exact hgrows s r hr

variable {In Out NetQ NetR NetQ₂ NetR₂ : Type}

/-- `localSim π` is uniform strict PPT whenever `π` is, over any ideal network port. -/
theorem Protocol.IsPPT.localSim {π : Protocol n In Out NetQ NetR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    (net₂ : WordPort NetQ₂ NetR₂)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (h : π.IsPPT party net) :
    (UC.localSim π : Adversary n _ _ NetQ₂ NetR₂).IsPPT net₂ (WordPort.sum party net) := by
  obtain ⟨c⟩ := h.corruptRouter hparty
  have hprep : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
        (x.1, ((Sum.inr () : Unit ⊕ Unit), x.2.1.2), x.2.2))
      (encHandlerCall (encPPTParam n) (encFinite Unit) encBits)
      (encHandlerCall (encPPTParam n) (encFinite (Unit ⊕ Unit)) encBits) := by
    unfold encHandlerCall
    realize_ppt
  refine ⟨{
    codec := c.codec
    init := c.init
    handle := ((c.handle.preprocess hprep).isPPTOn_runEmptyOracle.isOraclePPTOn
      (Operation := Unit)).congr fun x State oracle s => ?_
    normalize := c.normalize
    growth := c.growth
    growth_poly := c.growth_poly
    preserve := fun p req s r hr => ?_ }⟩
  · refine congrArg (ProbOracleComp.runWith oracle · s) ?_
    dsimp only [wordHandle, UC.localSim, StateT.run]
    rw [ProbOracleComp.lowerWith_sample, ← ProbOracleComp.sample_map]
    refine congrArg ProbOracleComp.sample ?_
    rw [ProbOracleComp.lowerWith, ← ProbOracleComp.simulate_map, ProbOracleComp.run_simulate]
    refine Eq.trans ?_ (Machine.closeProgram_map _ _)
    exact congrArg (fun O => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin O) _)
      (funext fun q => q.elim)
  · obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    dsimp only [UC.localSim, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_sample] at hy
    have hy' := mem_support_lowerWith_empty_of_mem_closeProgram p.replyBound _
      ((congrArg (y ∈ ·) (ProbOracleComp.support_sample _)).mp hy)
    exact c.preserve p (.inr (), req.2) s _ (OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy', rfl⟩)

/-- `fullCorruptionSim π S` is uniform strict PPT whenever `S` and `π` are. -/
theorem Adversary.IsPPT.fullCorruptionSim {π : Protocol n In Out NetQ NetR}
    {S : Adversary n (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) NetQ₂ NetR₂}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {net₂ : WordPort NetQ₂ NetR₂}
    (hS : S.IsPPT net₂ (WordPort.sum party net))
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hπ : π.IsPPT party net) :
    (UC.fullCorruptionSim π S).IsPPT net₂ (WordPort.sum party net) :=
  (hπ.localSim net₂ hparty).ite_corrupted (· = Finset.univ) hS

end PPT

end Cslib.Crypto.Protocols.UC
