/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.HiddenReply
import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.LateHits
import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Recording
import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Run
import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.TableLocal

/-!
# First-hit comparison on two eleven-bit cells

A one-bit address selects the cell for a coherent query. We then read cell
`true` classically. Even a score that sees both the read and the extraction
outcome changes by at most one half on a unit vector.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Extraction

open Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum
  OracleLayout OracleHistory Extraction RoutedOracle

private abbrev Device := (Fin 1 ⊕ Fin 11) ⊕ ROWires Bool 11

private noncomputable abbrev layout : DBLayout Device Bool 11 := roLayout.map Function.Embedding.inr

private abbrev address : Fin 1 ↪ Device := Function.Embedding.inl.trans Function.Embedding.inl

private abbrev answer : Fin 11 ↪ Device := Function.Embedding.inr.trans Function.Embedding.inl

private theorem wires : layout.QueryWires address answer :=
  ⟨⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩,
    ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩,
    fun _ _ h => Sum.inl_ne_inr (Sum.inl_injective h)⟩

private noncomputable def probe : ProbOracleComp (ClosedPorts Device) (Fin 11 → Bool) :=
  PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨_, layout.queryEmb address answer wires,
    .unitary (typedQueryGate (fun _ => .refl _) fun b => some (b 0))⟩)) fun _ =>
      readStep (fun _ => .refl _) layout true PFunctor.FreeM.pure

private theorem cost : DBLocal layout 2 probe :=
  .query address answer wires (fun b => some (b 0)) _
    (.read true PFunctor.FreeM.pure fun v => .pure v)

example {Ref : Type} [Fintype Ref] [DecidableEq Ref] (t : Fin 11 → Bool)
    (f : (Fin 11 → Bool) → Option Bool → ℝ)
    (hf : ∀ a i, 0 ≤ f a i) (hf' : ∀ a i, f a i ≤ 1)
    (ψ : EuclideanSpace ℂ (ClosedDev Device Ref)) (hψ : ‖ψ‖ = 1) :
    |massFirst (layout.firstHitMeas Ref t) probe ψ f -
      massLast (layout.firstHitMeas Ref t) probe ψ f| ≤ 1 / 2 := by
  refine (cost.abs_massFirst_sub_massLast_le Ref t f hf hf' ψ).trans ?_
  rw [hψ, show (2 : ℝ) / 2 ^ 11 = (1 / 32 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  norm_num

/-! ### Extra-wire layout, table locality, and recording comparison -/

private abbrev ExtraOracle := ROWires Bool 11 ⊕ Fin 2

private noncomputable abbrev extraLayout : DBLayout ExtraOracle Bool 11 :=
  roLayout.map Function.Embedding.inl

private abbrev recWires : Fin 2 ↪ ExtraOracle := Function.Embedding.inr

private def recEncFun : Option Bool → Fin 2 → Bool
  | none => ![false, false]
  | some false => ![true, false]
  | some true => ![true, true]

private def recEnc : Option Bool ↪ (Fin 2 → Bool) :=
  ⟨recEncFun, by decide⟩

private abbrev addr1 (b : Fin 1 → Bool) : Option Bool := some (b 0)

private noncomputable def doubleRead :
    ProbOracleComp (QPorts Empty (Port.Lend (X := Bool) 1 11)
      (Port.Reply fun _ => Fin 11 → Bool)) Bool := do
  let x ← ProbOracleComp.query (.inr ⟨.read true, Function.Embedding.ofIsEmpty⟩)
  let y ← ProbOracleComp.query (.inr ⟨.read true, Function.Embedding.ofIsEmpty⟩)
  return x == y

example (ρ : DeviceState (Wires.card Empty) Unit Unit) :
    (RoutedOracle.layoutCompressedRO (fun _ => Fin 11 → Bool) addr1
      (fun _ => .refl _) extraLayout).run doubleRead ρ = PMF.pure true := by
  rw [RoutedOracle.run_layoutCompressedRO_eq_tableRO, QMachine.run_eq_bind]
  suffices ∀ T : TableRegister.Table (fun _ : Bool => Fin 11 → Bool),
      (ProbOracleComp.runWith (closedHandler (Empty ⊕ Empty))
        (Prod.fst <$> ((TableRO (fun _ => Fin 11 → Bool) addr1
          (fun _ => .refl _)).host Empty).runFrom doubleRead T)
        (zeroExtend ρ (Wires.card Empty))).map Prod.fst = PMF.pure true by
    simp_rw [this]
    simp
  intro T
  change (PMF.pure (T true == T true, _)).map Prod.fst = PMF.pure true
  simp

private noncomputable def twoCall :
    ProbOracleComp (QPorts (Fin (1 + 11)) (Port.Lend (X := Bool) 1 11)
      (Port.Reply fun _ => Fin 11 → Bool)) (Fin 11 → Bool) := do
  let _ ← ProbOracleComp.query
    (spec := QPorts (Fin (1 + 11)) (Port.Lend (X := Bool) 1 11)
      (Port.Reply fun _ => Fin 11 → Bool))
    (.inr ⟨.query fun _ => false, Function.Embedding.refl _⟩)
  ProbOracleComp.query
    (spec := QPorts (Fin (1 + 11)) (Port.Lend (X := Bool) 1 11)
      (Port.Reply fun _ => Fin 11 → Bool))
    (.inr ⟨.read true, Function.Embedding.ofIsEmpty⟩)

example : TableLocal Unit 2
    (fun T => Prod.fst <$> ((TableRO (fun _ => Fin 11 → Bool) addr1
      (fun _ => .refl _)).host (Fin (1 + 11))).runFrom twoCall T) := by
  refine RoutedOracle.tableLocal_runFrom_tableRO addr1 (fun _ => .refl _) Unit twoCall ?_
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by change 1 ≤ 2; omega, fun _ => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by change 1 ≤ 1; omega, fun _ => ?_⟩
  exact OracleComp.IsCostBounded.pure _ _

private theorem extraLayout_avoids :
    extraLayout.Avoids (Function.Embedding.ofIsEmpty (α := Empty) (β := ExtraOracle)) :=
  fun e => e.elim

private theorem extraLayout_misses_rec : extraLayout.MissesDB recWires :=
  fun _ _ => Sum.inr_ne_inl

/-- Zero-request run (`q = 0`): the recording and uniform-table expectations match exactly. -/
example {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ψ : EuclideanSpace ℂ (ClosedDev Empty Ref)) (hψ : ‖ψ‖ = 1)
    (f : Bool → ℝ) (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    ∑ b, f b * ((ProbOracleComp.runWith (closedHandler ExtraOracle)
        ((PFunctor.FreeM.pure (Sum.inl true) :
          ProbOracleComp (ClosedPorts ExtraOracle) (Bool ⊕ (Fin 11 → Bool) × Empty)) >>=
          Sum.elim pure fun p =>
            recordFirstHitStep extraLayout recWires extraLayout_misses_rec recEnc p.1
              fun _ => p.2.elim)
        (pureDeviceState (embedVec (DBLayout.devEmb Ref extraLayout Function.Embedding.ofIsEmpty) ψ)
          ((norm_embedVec ψ).trans hψ))).map Prod.fst b).toReal =
      (Fintype.card (TableRegister.Table (fun _ : Bool => Fin 11 → Bool)) : ℝ)⁻¹ *
        ∑ _ : TableRegister.Table (fun _ : Bool => Fin 11 → Bool), ∑ b, f b *
          ((ProbOracleComp.runWith (closedHandler Empty)
            ((PFunctor.FreeM.pure (Sum.inl true) :
              ProbOracleComp (ClosedPorts Empty) (Bool ⊕ (Fin 11 → Bool) × Empty)) >>=
              Sum.elim pure fun p => p.2.elim)
            (pureDeviceState ψ hψ)).map Prod.fst b).toReal := by
  have h := abs_expect_recordFirstHit_sub_table_le (q := 0) extraLayout_avoids recWires
    extraLayout_misses_rec (fun _ e => e.elim) recEnc Ref (γ := Empty)
    (.pure (Sum.inl true))
    (Y₂ := fun _ c _ => c.elim) (Y₂' := fun _ c => c.elim)
    (fun _ c => c.elim) (fun _ c => c.elim) ψ hψ f hf0 hf1
  rw [Nat.cast_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  exact h

/-- One-request run with a single-read continuation (`q = 1`, `n = 11`): gap at most `1 / 4`. -/
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] (t : Fin 11 → Bool)
    (ψ : EuclideanSpace ℂ (ClosedDev Empty Ref)) (hψ : ‖ψ‖ = 1)
    (f : (Fin 11 → Bool) → ℝ) (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    |∑ b, f b * ((ProbOracleComp.runWith (closedHandler ExtraOracle)
        ((PFunctor.FreeM.pure (Sum.inr (t, ())) :
          ProbOracleComp (ClosedPorts ExtraOracle) ((Fin 11 → Bool) ⊕ (Fin 11 → Bool) × Unit)) >>=
          Sum.elim pure fun p =>
            recordFirstHitStep extraLayout recWires extraLayout_misses_rec recEnc p.1
              fun _ => readStep (fun _ => .refl _) extraLayout true PFunctor.FreeM.pure)
        (pureDeviceState (embedVec (DBLayout.devEmb Ref extraLayout Function.Embedding.ofIsEmpty) ψ)
          ((norm_embedVec ψ).trans hψ))).map Prod.fst b).toReal -
      (Fintype.card (TableRegister.Table (fun _ : Bool => Fin 11 → Bool)) : ℝ)⁻¹ *
        ∑ T : TableRegister.Table (fun _ : Bool => Fin 11 → Bool), ∑ b, f b *
          ((ProbOracleComp.runWith (closedHandler Empty)
            ((PFunctor.FreeM.pure (Sum.inr (t, ())) :
              ProbOracleComp (ClosedPorts Empty) ((Fin 11 → Bool) ⊕ (Fin 11 → Bool) × Unit)) >>=
              Sum.elim pure fun _ => PFunctor.FreeM.pure (T true))
            (pureDeviceState ψ hψ)).map Prod.fst b).toReal| ≤ 1 / 4 := by
  have h := abs_expect_recordFirstHit_sub_table_le (q := 1) extraLayout_avoids recWires
    extraLayout_misses_rec (fun _ e => e.elim) recEnc Ref (γ := Unit)
    (.pure (Sum.inr (t, ())))
    (Y₂ := fun _ _ T => PFunctor.FreeM.pure (T true))
    (Y₂' := fun _ _ => readStep (fun _ => .refl _) extraLayout true PFunctor.FreeM.pure)
    (fun _ _ => .read true (fun v _ => PFunctor.FreeM.pure v) PFunctor.FreeM.pure fun v => .pure v)
    (fun _ _ => .read true PFunctor.FreeM.pure fun v => .pure v)
    ψ hψ f hf0 hf1
  refine h.trans ?_
  rw [Nat.cast_one, one_mul, show (2 : ℝ) / 2 ^ 11 = (1 / 32 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  norm_num

/-! ### Collision growth and late-disagreement client witnesses -/

/-- Collision growth on the two-call query-then-read probe (`q = 2`, `n = 11`): collision mass at
most `1 / 72` from any `0`-sparse unit vector. -/
example {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (φ : EuclideanSpace ℂ (ClosedDev Device Ref)) (hφ : layout.CSparse Ref 0 φ) (hnorm : ‖φ‖ = 1) :
    ∑ h : History probe, History.weight probe h *
      ‖(collisionProj
          (fun z : ClosedDev Device Ref => dbDec (layout.dbWires z.1))
          (fun _ v => v)).toEuclideanLin
        ((placedKraus Ref probe h).toEuclideanLin φ)‖ ^ 2 ≤ 1 / 72 := by
  refine (cost.collisionMass_le Ref φ hφ).trans ?_
  rw [hnorm]
  norm_num

/-- Zero-request run (`q = 0`, `r = 0`): late-disagreement expectation is at most `0`. -/
example {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ψ : EuclideanSpace ℂ (ClosedDev Empty Ref)) (hψ : ‖ψ‖ = 1) :
    ∑ p : Bool × Option (Option Bool),
      (match p.2 with
      | none => (0 : ℝ)
      | some ξ => if ∃ x ∈ (∅ : Finset Bool), some x ≠ ξ then 1 else 0) *
      ((ProbOracleComp.runWith (closedHandler ExtraOracle)
        ((PFunctor.FreeM.pure (Sum.inl true) :
          ProbOracleComp (ClosedPorts ExtraOracle) (Bool ⊕ (Fin 11 → Bool) × Empty)) >>=
          Sum.elim (fun b => pure (b, none))
            (fun p => recordFirstHitStep extraLayout recWires extraLayout_misses_rec recEnc p.1
              fun ξ => (fun b => (b, some ξ)) <$> p.2.elim))
        (pureDeviceState (embedVec (DBLayout.devEmb Ref extraLayout Function.Embedding.ofIsEmpty) ψ)
          ((norm_embedVec ψ).trans hψ))).map Prod.fst p).toReal ≤ 0 := by
  have h := expect_recordFirstHit_lateDisagree_le (q := 0) (r := 0) extraLayout_avoids recWires
    extraLayout_misses_rec (fun _ e => e.elim) recEnc Ref (γ := Empty)
    (.pure (Sum.inl true))
    (Y₂ := fun _ c _ => c.elim) (Y₂' := fun _ c => c.elim)
    (fun _ c => c.elim)
    (.pure true)
    (fun _ => ∅) (fun _ => by simp) (fun _ c => c.elim) ψ hψ
  refine h.trans ?_
  norm_num

/-- Hit-after-miss / single-read run (`q = 1`, `r = 1`, `n = 11`): late-disagreement expectation
is at most `1 / 3`. -/
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] (t : Fin 11 → Bool)
    (ψ : EuclideanSpace ℂ (ClosedDev Empty Ref)) (hψ : ‖ψ‖ = 1) :
    let readHits : Bool → Finset Bool := fun hit => if hit then {true} else ∅
    ∑ p : Bool × Option (Option Bool),
      (match p.2 with
      | none => (0 : ℝ)
      | some ξ => if ∃ x ∈ readHits p.1, some x ≠ ξ then 1 else 0) *
      ((ProbOracleComp.runWith (closedHandler ExtraOracle)
        ((PFunctor.FreeM.pure (Sum.inr (t, ())) :
          ProbOracleComp (ClosedPorts ExtraOracle) (Bool ⊕ (Fin 11 → Bool) × Unit)) >>=
          Sum.elim (fun b => pure (b, none))
            (fun p => recordFirstHitStep extraLayout recWires extraLayout_misses_rec recEnc p.1
              fun ξ => (fun b => (b, some ξ)) <$>
                readStep (fun _ => .refl _) extraLayout true
                  fun v => PFunctor.FreeM.pure (decide (v = p.1))))
        (pureDeviceState (embedVec (DBLayout.devEmb Ref extraLayout Function.Embedding.ofIsEmpty) ψ)
          ((norm_embedVec ψ).trans hψ))).map Prod.fst p).toReal ≤ 1 / 3 := by
  intro readHits
  have h := expect_recordFirstHit_lateDisagree_le (q := 1) (r := 1) extraLayout_avoids recWires
    extraLayout_misses_rec (fun _ e => e.elim) recEnc Ref (γ := Unit)
    (.pure (Sum.inr (t, ())))
    (Y₂ := fun t' _ T => PFunctor.FreeM.pure (decide (T true = t')))
    (Y₂' := fun t' _ => readStep (fun _ => .refl _) extraLayout true
      fun v => PFunctor.FreeM.pure (decide (v = t')))
    (fun t' _ => Coupled.read (enc := fun _ => Function.Embedding.refl _)
      (L := extraLayout) (ι := Function.Embedding.ofIsEmpty) true
      (fun (v : Fin 11 → Bool) _ => PFunctor.FreeM.pure (decide (v = t')))
      (fun v => PFunctor.FreeM.pure (decide (v = t'))) fun v => .pure (decide (v = t')))
    (.read true (fun v => PFunctor.FreeM.pure (decide (v = t))) fun v => .pure (decide (v = t)))
    readHits
    (fun b => by
      cases b <;> simp [readHits])
    (fun t' _ T h x hx => by
      cases h
      dsimp only [History.output, readHits] at hx
      split_ifs at hx with hv
      · simp only [Finset.mem_singleton] at hx
        subst hx
        exact of_decide_eq_true hv
      · simp at hx)
    ψ hψ
  refine h.trans ?_
  rw [show (2 : ℝ) / 2 ^ 11 = (1 / 32 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  norm_num

/-! ### Full `HiddenReply` `QMachine` client witnesses -/

/-- A caller making a single classical read and zero extraction requests. -/
private noncomputable def hiddenNoExtract (t : Fin 11 → Bool) :
    ProbOracleComp (QPorts Empty (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply) Bool := do
  let v ← ProbOracleComp.query
    (spec := QPorts Empty (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply)
    (.inr ⟨.ro (.read true), Function.Embedding.ofIsEmpty⟩)
  return decide (v = t)

/-- A caller issuing an extraction request, a second (ignored) extraction request, a coherent
query, and a classical read returning the full bit string. -/
private noncomputable def hiddenMultiExtract (t₁ t₂ : Fin 11 → Bool) :
    ProbOracleComp (QPorts (Fin (1 + 11)) (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply)
      (Fin 11 → Bool) := do
  let _ ← ProbOracleComp.query
    (spec := QPorts (Fin (1 + 11)) (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply)
    (.inr ⟨.extract t₁, Function.Embedding.ofIsEmpty⟩)
  let _ ← ProbOracleComp.query
    (spec := QPorts (Fin (1 + 11)) (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply)
    (.inr ⟨.ro (.query fun _ => false), Function.Embedding.refl _⟩)
  let _ ← ProbOracleComp.query
    (spec := QPorts (Fin (1 + 11)) (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply)
    (.inr ⟨.extract t₂, Function.Embedding.ofIsEmpty⟩)
  ProbOracleComp.query
    (spec := QPorts (Fin (1 + 11)) (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply)
    (.inr ⟨.ro (.read true), Function.Embedding.ofIsEmpty⟩)

private theorem sqrt_two_div_pow11 : √((2 : ℝ) / 2 ^ 11) = 1 / 32 := by
  rw [show (2 : ℝ) / 2 ^ 11 = (1 / 32 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 32)]

/-- Run without an extraction request (`q = 1`, `r = 1`, `n = 11`, arbitrary mixed state `ρ`):
distinguishing advantage at most `1 / 4` and late-disagreement probability at most `1 / 3`. -/
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] (t : Fin 11 → Bool)
    (ρ : DeviceState (Wires.card Empty) Ref Unit) :
    |(((extractRO addr1).run (hiddenNoExtract t) ρ) true).toReal -
        (((tableHiddenRO addr1).run (hiddenNoExtract t) ρ) true).toReal| ≤ 1 / 4 ∧
      (((runExtractRO addr1 (hiddenNoExtract t) ρ).map
        (fun p => p.2.lateDisagree)) true).toReal ≤ 1 / 3 := by
  have hq : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) (hiddenNoExtract t) 1 :=
    OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.queryReadCost], fun _ => OracleComp.IsCostBounded.pure _ _⟩
  have hr : OracleComp.IsCostBounded (portCost HiddenPort.readCost) (hiddenNoExtract t) 1 :=
    OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.readCost], fun _ => OracleComp.IsCostBounded.pure _ _⟩
  constructor
  · refine (abs_extractRO_sub_tableHiddenRO_le addr1 (hiddenNoExtract t) hq ρ).trans ?_
    rw [sqrt_two_div_pow11]
    norm_num
  · refine (prob_extractRO_lateDisagree_le addr1 (hiddenNoExtract t) hq hr ρ).trans ?_
    rw [sqrt_two_div_pow11]
    norm_num

/-- Run with multiple extraction requests, a coherent query, and a post-request read (`q = 2`,
`r = 1`, `n = 11`, arbitrary mixed state `ρ`): expected score gap at most `1 / 2` and
late-disagreement probability at most `3 / 5`. -/
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] (t₁ t₂ : Fin 11 → Bool)
    (ρ : DeviceState (Wires.card (Fin (1 + 11))) Ref Unit)
    (f : (Fin 11 → Bool) → ℝ) (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    |∑ b, f b * (((layoutExtractRO addr1 extraLayout recWires extraLayout_misses_rec recEnc).run
          (hiddenMultiExtract t₁ t₂) ρ) b).toReal -
        ∑ b, f b * (((tableHiddenRO addr1).run (hiddenMultiExtract t₁ t₂) ρ) b).toReal| ≤ 1 / 2 ∧
      (((runExtractRO addr1 (hiddenMultiExtract t₁ t₂) ρ).map
        (fun p => p.2.lateDisagree)) true).toReal ≤ 3 / 5 := by
  have hq : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost)
      (hiddenMultiExtract t₁ t₂) 2 := by
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.queryReadCost], fun _ => ?_⟩
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.queryReadCost], fun _ => ?_⟩
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.queryReadCost], fun _ => ?_⟩
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.queryReadCost], fun _ => ?_⟩
    exact OracleComp.IsCostBounded.pure _ _
  have hr : OracleComp.IsCostBounded (portCost HiddenPort.readCost)
      (hiddenMultiExtract t₁ t₂) 1 := by
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.readCost], fun _ => ?_⟩
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.readCost], fun _ => ?_⟩
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.readCost], fun _ => ?_⟩
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.readCost], fun _ => ?_⟩
    exact OracleComp.IsCostBounded.pure _ _
  constructor
  · refine (abs_expect_layoutExtractRO_sub_tableHiddenRO_le addr1 extraLayout recWires
      extraLayout_misses_rec recEnc (hiddenMultiExtract t₁ t₂) hq ρ f hf0 hf1).trans ?_
    rw [sqrt_two_div_pow11]
    norm_num
  · refine (prob_extractRO_lateDisagree_le addr1 (hiddenMultiExtract t₁ t₂) hq hr ρ).trans ?_
    rw [sqrt_two_div_pow11]
    norm_num

/-- Hit-after-miss caller with an infinite return type `ℕ` (witnessing that
`prob_layoutExtractRO_lateDisagree_le` does not require `Fintype β`): extracts `t`, reads cell
`true`, and returns `1` on a hit and `0` on a miss. -/
private noncomputable def hiddenHitAfterMiss (t : Fin 11 → Bool) :
    ProbOracleComp (QPorts Empty (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply) ℕ := do
  let _ ← ProbOracleComp.query
    (spec := QPorts Empty (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply)
    (.inr ⟨.extract t, Function.Embedding.ofIsEmpty⟩)
  let v ← ProbOracleComp.query
    (spec := QPorts Empty (HiddenPort.Lend (X := Bool) 1 11) HiddenPort.Reply)
    (.inr ⟨.ro (.read true), Function.Embedding.ofIsEmpty⟩)
  return if v = t then 1 else 0

/-- Single-request hit-after-miss run with non-`Fintype` output `ℕ` (`q = 1`, `r = 1`, `n = 11`):
late-disagreement probability at most `1 / 3`. -/
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] (t : Fin 11 → Bool)
    (ρ : DeviceState (Wires.card Empty) Ref Unit) :
    (((runLayoutExtractRO addr1 extraLayout recWires extraLayout_misses_rec recEnc
      (hiddenHitAfterMiss t) ρ).map (fun p => p.2.lateDisagree)) true).toReal ≤ 1 / 3 := by
  have hq : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost)
      (hiddenHitAfterMiss t) 1 := by
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.queryReadCost], fun _ => ?_⟩
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.queryReadCost], fun _ => ?_⟩
    exact OracleComp.IsCostBounded.pure _ _
  have hr : OracleComp.IsCostBounded (portCost HiddenPort.readCost)
      (hiddenHitAfterMiss t) 1 := by
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.readCost], fun _ => ?_⟩
    refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [portCost, HiddenPort.readCost], fun _ => ?_⟩
    exact OracleComp.IsCostBounded.pure _ _
  refine (prob_layoutExtractRO_lateDisagree_le addr1 extraLayout recWires extraLayout_misses_rec
    recEnc (hiddenHitAfterMiss t) hq hr ρ).trans ?_
  rw [sqrt_two_div_pow11]
  norm_num

end CslibFrontierTests.Crypto.Extraction
