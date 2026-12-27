/-
Copyright (c) 2026 Peter Rindal, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.FirstHit
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Theorem
import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Support

/-!
# Recording a first hit alongside a layout-parameterized compressed oracle

This module proves database-side query locality for hosted `RoutedOracle.layoutCompressedRO`
executions and bounds the effect of inserting a wire-level first-hit recording step between two
coupled stages of a closed program.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.firstHitXorGate`: the reversible XOR gate copying
  the encoded first-hit index for target `t` from dense database wires into an `m`-wire register.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.recordFirstHitStep`: the wire-level step that XORs
  the encoded first-hit address into private wires `rec`, measures `rec`, resets it to zero, and
  passes the decoded `Option X` to a continuation.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.dbLocal_runFrom_layoutCompressedRO`: hosting a
  `q`-bounded caller on `RoutedOracle.layoutCompressedRO` produces a `DBLocal` program.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.histMass_recordFirstHitStep`: on any vector whose
  support vanishes when `rec` is nonzero, `recordFirstHitStep` acts as the projective first-hit
  measurement `DBLayout.firstHitMeas`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.abs_histMass_recordFirstHit_sub_massLast_le`:
  moving the recorded first-hit measurement to the end of a `q`-bounded second stage changes any
  `[0, 1]`-valued score by at most `q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.abs_histMass_recordFirstHit_sub_pathMass_le`:
  when the score ignores the recorded address, recording differs from the coupled table
  experiment's `pathMass` by at most `q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.abs_expect_recordFirstHit_sub_table_le`: expected
  score comparison between the two-stage recording experiment (with recorded address hidden from
  `Y₂'` and `f`) and the uniform-table experiment on any pure unit state `ψ` on `W` and `Ref`.

## References

* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum
  Random-Oracle Model*][DonFehrMajenzSchaffner2022]
-/

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

open Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle OracleHistory

public section

/-- Reversible XOR gate copying the encoded first-hit index for target `t` from the dense database
wires into an `m`-wire recording register. -/
@[expose] noncomputable def firstHitXorGate {X : Type} [Fintype X] [LinearOrder X]
    {n m : ℕ} (t : Fin n → Bool) (recEnc : Option X ↪ (Fin m → Bool)) :
    Cslib.Quantum.Gate (Fintype.card X * (n + 1) + m) :=
  Cslib.Quantum.xorGate fun d =>
    recEnc (Cslib.Quantum.CompressedOracle.firstHit (OracleLayout.DBLayout.valueHit t)
      (Cslib.Quantum.CompressedOracle.dbWiresEquiv X n d))

/-- Wire-level first-hit recording step: XOR the encoded first-hit address into the private wires
`rec`, measure `rec`, reset `rec` to zero, and pass the decoded `Option X` to `cont`. -/
@[expose] noncomputable def recordFirstHitStep {V : Type} [Wires V] {X : Type} [Fintype X]
    [LinearOrder X] {n m : ℕ} (L : OracleLayout.DBLayout V X n) (rec : Fin m ↪ V)
    (hrec : L.MissesDB rec) (recEnc : Option X ↪ (Fin m → Bool))
    (t : Fin n → Bool) {α : Type} (cont : Option X → ProbOracleComp (ClosedPorts V) α) :
    ProbOracleComp (ClosedPorts V) α :=
  PFunctor.FreeM.liftBind
    (Sum.inr (Sum.inl ⟨Fintype.card X * (n + 1) + m,
      OracleLayout.appendEmb L.dbEnum rec (fun _ j h => hrec j _ h.symm),
      .unitary (firstHitXorGate t recEnc)⟩)) fun _ =>
    PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨m, rec, .measure⟩)) fun h =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨m, rec, .unitary (OracleLayout.xorConstGate h)⟩))
        fun _ => cont (Cslib.Quantum.CompressedOracle.typedDecode recEnc h)

/-- Simulating `recordFirstHitStep` along a wire embedding transports both the database layout and
the recording wires. -/
theorem simulate_recordFirstHitStep {V V' : Type} [Wires V] [Wires V'] {X : Type}
    [Fintype X] [LinearOrder X] {n m : ℕ} (L : OracleLayout.DBLayout V X n)
    (rec : Fin m ↪ V) (hrec : L.MissesDB rec) (recEnc : Option X ↪ (Fin m → Bool))
    (f : V ↪ V') (t : Fin n → Bool) {α : Type}
    (cont : Option X → ProbOracleComp (ClosedPorts V) α) :
    ProbOracleComp.simulate (wireMap f) (recordFirstHitStep L rec hrec recEnc t cont) =
      recordFirstHitStep (L.map f) (rec.trans f)
        (fun i p h => hrec i p (f.injective h)) recEnc t fun ξ =>
        ProbOracleComp.simulate (wireMap f) (cont ξ) := by
  unfold recordFirstHitStep
  have h : (OracleLayout.appendEmb L.dbEnum rec (fun _ j h => hrec j _ h.symm)).trans f =
      OracleLayout.appendEmb (L.map f).dbEnum (rec.trans f)
        (fun _ j h => hrec j _ (f.injective h.symm)) :=
    OracleLayout.DBLayout.appendEmb_trans L.dbEnum rec _ f
  rw [← h]
  rfl

/-! ### Locality of hosted runs -/

/-- Hosting a caller of port budget at most `q` on `RoutedOracle.layoutCompressedRO` produces a
`DBLocal` program with respect to `OracleLayout.jointLayout L WZ`. -/
theorem dbLocal_runFrom_layoutCompressedRO {X : Type} [Fintype X]
    [LinearOrder X] {O : Type} [Wires O] {n a : ℕ} (L : OracleLayout.DBLayout O X n)
    (addr : (Fin a → Bool) → Option X)
    {WZ β : Type} [Wires WZ]
    (Z : ProbOracleComp (QPorts WZ (RoutedOracle.Port.Lend (X := X) a n)
      (RoutedOracle.Port.Reply fun _ => Fin n → Bool)) β)
    {q : ℕ} (hZ : OracleComp.IsCostBounded (portCost fun _ => 1) Z q) :
    DBLocal (OracleLayout.jointLayout L WZ) q
      (Prod.fst <$> ((RoutedOracle.layoutCompressedRO (fun _ => Fin n → Bool) addr
        (fun _ => Function.Embedding.refl _) L).host WZ).runFrom Z ()) := by
  induction hZ with
  | pure b _ =>
    exact .pure b
  | liftBind qq cont m _ ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨p, l⟩)
    · exact .sample k
        (fun i => Prod.fst <$> ((RoutedOracle.layoutCompressedRO (fun _ => Fin n → Bool) addr
          (fun _ => Function.Embedding.refl _) L).host WZ).runFrom (cont i) ())
        ih
    · exact DBLocal.same (L := OracleLayout.jointLayout L WZ) (w.trans Function.Embedding.inl)
        ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩ U
        (fun _ => Prod.fst <$> ((RoutedOracle.layoutCompressedRO (fun _ => Fin n → Bool) addr
          (fun _ => Function.Embedding.refl _) L).host WZ).runFrom (cont ()) ())
        (ih ())
    · exact DBLocal.measure (L := OracleLayout.jointLayout L WZ) (w.trans Function.Embedding.inl)
        ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩
        (fun x => Prod.fst <$> ((RoutedOracle.layoutCompressedRO (fun _ => Fin n → Bool) addr
          (fun _ => Function.Embedding.refl _) L).host WZ).runFrom (cont x) ())
        ih
    · cases p with
      | query S =>
        have h := DBLocal.query (L := OracleLayout.jointLayout L WZ)
          (((Fin.castAddEmb n).trans (l.trans Function.Embedding.inl)).trans
            (OracleLayout.progEmb WZ))
          (((Fin.natAddEmb a).trans (l.trans Function.Embedding.inl)).trans
            (OracleLayout.progEmb WZ))
          (OracleLayout.lentQuery L l)
          (RoutedOracle.routedAddr addr S)
          (fun _ => Prod.fst <$> ((RoutedOracle.layoutCompressedRO (fun _ => Fin n → Bool) addr
            (fun _ => Function.Embedding.refl _) L).host WZ).runFrom (cont ()) ())
          (ih ())
        rw [RoutedOracle.queryWires_resolve L l] at h
        exact h
      | read x =>
        have h := DBLocal.read (L := OracleLayout.jointLayout L WZ) x
          (fun v => Prod.fst <$> ((RoutedOracle.layoutCompressedRO (fun _ => Fin n → Bool) addr
            (fun _ => Function.Embedding.refl _) L).host WZ).runFrom (cont v) ())
          ih
        -- Unfold one hosted read step to expose `ProbOracleComp.simulate (wireMap (resolve l))`.
        change DBLocal (OracleLayout.jointLayout L WZ) _
          (Prod.fst <$> (ProbOracleComp.simulate (wireMap (resolve l))
            (RoutedOracle.readStep (fun _ => Function.Embedding.refl _)
              (L.map Function.Embedding.inl) x (fun v => pure (v, ()))) >>=
            fun res => ((RoutedOracle.layoutCompressedRO (fun _ => Fin n → Bool) addr
              (fun _ => Function.Embedding.refl _) L).host WZ).runFrom (cont res.1) res.2))
        rw [RoutedOracle.simulate_read]
        exact h

/-! ### Wire-level first-hit recording -/

/-- On any vector vanishing where the recording register `rec` is nonzero, `recordFirstHitStep`
acts on `histMass` identically to applying `DBLayout.firstHitMeas` and passing the outcome. -/
theorem histMass_recordFirstHitStep {V : Type} [Wires V] {X : Type} [Fintype X]
    [LinearOrder X] {n m : ℕ} (L : OracleLayout.DBLayout V X n) (rec : Fin m ↪ V)
    (hrec : L.MissesDB rec) (recEnc : Option X ↪ (Fin m → Bool))
    (Ref : Type) [Fintype Ref] [DecidableEq Ref] (t : Fin n → Bool) {α : Type}
    (cont : Option X → ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref))
    (hu : ∀ z : ClosedDev V Ref, u.ofLp z ≠ 0 → ∀ i, z.1 (Wires.equiv (W := V) (rec i)) = false)
    (s : α → ℝ) :
    OracleHistory.histMass (recordFirstHitStep L rec hrec recEnc t cont) u s =
      ∑ ξ, OracleHistory.histMass (cont ξ) ((L.firstHitMeas Ref t ξ).toEuclideanLin u) s := by
  classical
  simp only [recordFirstHitStep, firstHitXorGate, histMass_unitary, histMass_measure]
  set g := fun d => recEnc (firstHit (OracleLayout.DBLayout.valueHit t) (dbWiresEquiv X n d))
  have hg (z : ClosedDev V Ref) :
      g (z.1 ∘ (L.dbEnum.trans (Wires.equiv (W := V)).toEmbedding)) =
        recEnc (firstHit (OracleLayout.DBLayout.valueHit t) (L.dbWires z.1)) := by
    simp only [g, L.dbWiresEquiv_comp_dbEnum]
  simp_rw [OracleLayout.xorMeasureReset_apply Ref L.dbEnum rec (fun _ j h => hrec j _ h.symm) g _
    u hu]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image recEnc)),
    Finset.sum_image (fun _ _ _ _ heq => recEnc.injective heq)]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [typedDecode_apply]
    refine congrArg (fun M : Matrix _ _ ℂ => histMass (cont ξ) (M.toEuclideanLin u) s) ?_
    simp only [OracleLayout.DBLayout.firstHitMeas, outcomeProjection_eq_diagonal]
    exact congrArg Matrix.diagonal <| funext fun z => by simp only [hg z, recEnc.injective.eq_iff]
  · intro h _ hnot
    have hproj : outcomeProjection
        (fun z : ClosedDev V Ref => g (z.1 ∘ (L.dbEnum.trans (Wires.equiv (W := V)).toEmbedding)))
        h = 0 := by
      rw [outcomeProjection_eq_diagonal]
      exact Matrix.ext fun a b => by
        simp only [Matrix.diagonal_apply, Matrix.zero_apply, hg a, ite_eq_right_iff]
        exact fun _ heq => (hnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq⟩)).elim
    rw [hproj, map_zero, LinearMap.zero_apply, histMass_zero]

/-! ### Two-stage recording and uniform-table comparison -/

/-- Every vector in the range of `DBLayout.typedBridge` vanishes on basis states where a wire
`rec i` disjoint from both the database and `ι` is nonzero. -/
private theorem typedBridge_rec_eq_false {W V : Type} [Wires W] [Wires V]
    {X : Type} [Fintype X] [DecidableEq X]
    {A : X → Type} [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]
    {n m : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V} (hι : L.Avoids ι)
    (enc : (x : X) → A x ↪ (Fin n → Bool))
    (rec : Fin m ↪ V) (hrec : L.MissesDB rec) (hrec_ι : ∀ i j, rec i ≠ ι j)
    (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    (χ : EuclideanSpace ℂ (ClosedDev W Ref × Cslib.Quantum.TableRegister.Table A))
    (z : ClosedDev V Ref)
    (hz : (OracleLayout.DBLayout.typedBridge Ref enc hι χ).ofLp z ≠ 0) :
    ∀ i, z.1 (Wires.equiv (W := V) (rec i)) = false := by
  have hp : ∃ p, OracleLayout.DBLayout.typedBridgeEmb Ref enc hι p = z := by
    by_contra hn
    exact hz (embedVec_apply_of_not _ hn)
  obtain ⟨p, rfl⟩ := hp
  intro i
  rw [OracleLayout.DBLayout.typedBridgeEmb_apply]
  exact L.assemble_of_not ι _ _
    (fun ⟨j, hj⟩ => hrec_ι i _ ((Wires.equiv (W := V)).injective hj).symm)
    (fun ⟨q, hq⟩ => hrec i q ((Wires.equiv (W := V)).injective hq).symm)

/-- Deferring the recorded first-hit measurement until after a `q`-bounded continuation changes any
`[0, 1]`-valued score on the final output and optional recorded address by at most
`q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2`. -/
theorem abs_histMass_recordFirstHit_sub_massLast_le
    {W V : Type} [Wires W] [Wires V] {X : Type} [Fintype X] [LinearOrder X]
    {n m q : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V} (hι : L.Avoids ι)
    (rec : Fin m ↪ V) (hrec : L.MissesDB rec) (hrec_ι : ∀ i j, rec i ≠ ι j)
    (recEnc : Option X ↪ (Fin m → Bool))
    (Ref : Type) [Fintype Ref] [DecidableEq Ref] {β γ : Type}
    {Y₁ : Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) (β ⊕ (Fin n → Bool) × γ)}
    {Y₁' : ProbOracleComp (ClosedPorts V) (β ⊕ (Fin n → Bool) × γ)}
    (hC₁ : RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι Y₁ Y₁')
    {Y₂' : (Fin n → Bool) → γ → ProbOracleComp (ClosedPorts V) β}
    (hD₂ : ∀ t c, DBLocal L q (Y₂' t c))
    (φ : EuclideanSpace ℂ (ClosedDev W Ref ×
      Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool)))
    (f : β → Option (Option X) → ℝ) (hf0 : ∀ b o, 0 ≤ f b o) (hf1 : ∀ b o, f b o ≤ 1) :
    let u := OracleLayout.DBLayout.typedBridge Ref (fun _ => Function.Embedding.refl _) hι φ
    |OracleHistory.histMass (Y₁' >>= Sum.elim (fun b => pure (b, none)) (fun p =>
        recordFirstHitStep L rec hrec recEnc p.1 fun ξ => (fun b => (b, some ξ)) <$> Y₂' p.1 p.2))
        u (fun p => f p.1 p.2) -
      ∑ h : History Y₁', History.weight Y₁' h *
        (match History.output Y₁' h with
        | .inl b => f b none * ‖(OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u‖ ^ 2
        | .inr p => OracleHistory.massLast (L.firstHitMeas Ref p.1) (Y₂' p.1 p.2)
            ((OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u)
            (fun b ξ => f b (some ξ)))| ≤ q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2 := by
  intro u
  rw [histMass_bind, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ h : History Y₁',
        |History.weight Y₁' h *
          histMass
            (Sum.elim (fun b => pure (b, none))
              (fun p => recordFirstHitStep L rec hrec recEnc p.1
                fun ξ => (fun b => (b, some ξ)) <$> Y₂' p.1 p.2)
              (History.output Y₁' h))
            ((OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u) (fun p => f p.1 p.2) -
        History.weight Y₁' h *
          (match History.output Y₁' h with
          | .inl b => f b none * ‖(OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u‖ ^ 2
          | .inr p => OracleHistory.massLast (L.firstHitMeas Ref p.1) (Y₂' p.1 p.2)
              ((OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u)
              (fun b ξ => f b (some ξ)))|
      ≤ ∑ h : History Y₁', History.weight Y₁' h *
          (q * (8 * √(2 / 2 ^ n)) *
            ‖(OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u‖ ^ 2) := by
        refine Finset.sum_le_sum fun h _ => ?_
        set v := (OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u
        rw [← mul_sub, abs_mul, abs_of_nonneg (History.weight_nonneg Y₁' h)]
        refine mul_le_mul_of_nonneg_left ?_ (History.weight_nonneg Y₁' h)
        cases ho : History.output Y₁' h with
        | inl b =>
          -- `Sum.elim` on `.inl b` reduces to `PFunctor.FreeM.pure (b, none)`.
          change |histMass (PFunctor.FreeM.pure (b, none)) v (fun p => f p.1 p.2) -
            f b none * ‖v‖ ^ 2| ≤ _
          rw [histMass_pure, sub_self, abs_zero]
          positivity
        | inr p =>
          obtain ⟨χ, hχ⟩ := hC₁.exists_typedBridge_placedKraus hι φ h
          have hv : ∀ z : ClosedDev V Ref, v.ofLp z ≠ 0 →
              ∀ i, z.1 (Wires.equiv (W := V) (rec i)) = false :=
            fun z hz => typedBridge_rec_eq_false hι _ rec hrec hrec_ι Ref χ z (by rwa [← hχ])
          rw [Sum.elim_inr, histMass_recordFirstHitStep L rec hrec recEnc Ref p.1 _ v hv]
          simp_rw [histMass_map]
          -- Expose `massFirst_eq_sum_histMass` after simplifying the score composition.
          change |∑ ξ, histMass (Y₂' p.1 p.2) ((L.firstHitMeas Ref p.1 ξ).toEuclideanLin v)
              (fun b => f b (some ξ)) - _| ≤ _
          rw [← massFirst_eq_sum_histMass]
          exact (hD₂ p.1 p.2).abs_massFirst_sub_massLast_le Ref p.1 (fun b ξ => f b (some ξ))
            (fun _ _ => hf0 _ _) (fun _ _ => hf1 _ _) v
    _ = q * (8 * √(2 / 2 ^ n)) *
        ∑ h : History Y₁', History.weight Y₁' h *
          ‖(OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by ring
    _ = q * (8 * √(2 / 2 ^ n)) * ‖u‖ ^ 2 := by
        simp only [OracleLayout.placedKraus, History.sum_weight_mul_norm_sq]
    _ = q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2 := by
        rw [OracleLayout.DBLayout.norm_typedBridge]

/-- When the recorded first-hit address is discarded, the two-stage recording experiment's
`histMass` is within `q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2` of the coupled table experiment's
`pathMass`. -/
theorem abs_histMass_recordFirstHit_sub_pathMass_le
    {W V : Type} [Wires W] [Wires V] {X : Type} [Fintype X] [LinearOrder X]
    {n m q : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V} (hι : L.Avoids ι)
    (rec : Fin m ↪ V) (hrec : L.MissesDB rec) (hrec_ι : ∀ i j, rec i ≠ ι j)
    (recEnc : Option X ↪ (Fin m → Bool))
    (Ref : Type) [Fintype Ref] [DecidableEq Ref] {β γ : Type}
    {Y₁ : Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) (β ⊕ (Fin n → Bool) × γ)}
    {Y₁' : ProbOracleComp (ClosedPorts V) (β ⊕ (Fin n → Bool) × γ)}
    (hC₁ : RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι Y₁ Y₁')
    {Y₂ : (Fin n → Bool) → γ → Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) β}
    {Y₂' : (Fin n → Bool) → γ → ProbOracleComp (ClosedPorts V) β}
    (hC₂ : ∀ t c, RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι (Y₂ t c) (Y₂' t c))
    (hD₂ : ∀ t c, DBLocal L q (Y₂' t c))
    (φ : EuclideanSpace ℂ (ClosedDev W Ref ×
      Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool)))
    (f : β → ℝ) (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    |OracleHistory.histMass (Y₁' >>= Sum.elim pure
        (fun p => recordFirstHitStep L rec hrec recEnc p.1 fun _ => Y₂' p.1 p.2))
        (OracleLayout.DBLayout.typedBridge Ref (fun _ => Function.Embedding.refl _) hι φ) f -
      OracleHistory.pathMass (fun T => Y₁ T >>= Sum.elim pure (fun p => Y₂ p.1 p.2 T))
        φ (fun b _ => f b)| ≤ q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2 := by
  let u := OracleLayout.DBLayout.typedBridge Ref (fun _ => Function.Embedding.refl _) hι φ
  have hbound := abs_histMass_recordFirstHit_sub_massLast_le hι rec hrec hrec_ι recEnc Ref
    hC₁ hD₂ φ (fun b _ => f b) (fun b _ => hf0 b) (fun b _ => hf1 b)
  dsimp only at hbound
  have hfst :
      OracleHistory.histMass
          (Y₁' >>= Sum.elim (fun b => pure (b, none)) fun p =>
            recordFirstHitStep L rec hrec recEnc p.1 fun ξ =>
              (fun b => (b, some ξ)) <$> Y₂' p.1 p.2)
          u (fun p => f p.1) =
        OracleHistory.histMass (Y₁' >>= Sum.elim pure
          (fun p => recordFirstHitStep L rec hrec recEnc p.1 fun _ => Y₂' p.1 p.2)) u f := by
    rw [show (fun p : β × Option (Option X) => f p.1) = f ∘ Prod.fst from rfl,
      ← OracleHistory.histMass_map]
    congr 1
    rw [map_eq_bind_pure_comp, bind_assoc]
    congr 1
    funext a
    cases a with
    | inl b => rfl
    | inr p =>
      simp only [Sum.elim_inr, recordFirstHitStep, Bind.bind, PFunctor.FreeM.bind,
        map_eq_bind_pure_comp, PFunctor.FreeM.bind_assoc, Function.comp_apply,
        PFunctor.FreeM.pure_bind, PFunctor.FreeM.bind_pure]
  have hlast :
      (∑ h : History Y₁', History.weight Y₁' h *
          (match History.output Y₁' h with
          | .inl b => f b * ‖(OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u‖ ^ 2
          | .inr p => OracleHistory.massLast (L.firstHitMeas Ref p.1) (Y₂' p.1 p.2)
              ((OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u)
              (fun b _ => f b))) =
        OracleHistory.histMass (Y₁' >>= Sum.elim pure (fun p => Y₂' p.1 p.2)) u f := by
    rw [histMass_bind]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    cases History.output Y₁' h with
    | inl b => exact (histMass_pure b _ f).symm
    | inr p => exact massLast_const (L.sum_norm_sq_firstHitMeas Ref p.1) (Y₂' p.1 p.2) _ f
  have hcoup :
      OracleHistory.pathMass (fun T => Y₁ T >>= Sum.elim pure (fun p => Y₂ p.1 p.2 T))
          φ (fun b _ => f b) =
        OracleHistory.histMass (Y₁' >>= Sum.elim pure (fun p => Y₂' p.1 p.2)) u f :=
    (hC₁.bind (K := fun a T => Sum.elim pure (fun p => Y₂ p.1 p.2 T) a)
      (K' := Sum.elim pure (fun p => Y₂' p.1 p.2))
      (fun a => by
        cases a with
        | inl b => exact .pure b
        | inr p => exact hC₂ p.1 p.2)).pathMass_eq_histMass Ref hι φ f
  rw [hfst, hlast, ← hcoup] at hbound
  exact hbound

/-- For any pure unit state `ψ` on `W` and `Ref` and `[0, 1]`-valued score `f`, the expected
score of the two-stage recording experiment (with the recorded first-hit address hidden from
both `Y₂'` and `f`) differs from the uniform-table experiment by at most
`q * (8 * √(2 / 2 ^ n))`. -/
theorem abs_expect_recordFirstHit_sub_table_le
    {W V : Type} [Wires W] [Wires V] {X : Type} [Fintype X] [LinearOrder X]
    {n m q : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V} (hι : L.Avoids ι)
    (rec : Fin m ↪ V) (hrec : L.MissesDB rec) (hrec_ι : ∀ i j, rec i ≠ ι j)
    (recEnc : Option X ↪ (Fin m → Bool))
    (Ref : Type) [Fintype Ref] [DecidableEq Ref] {β γ : Type} [Fintype β]
    {Y₁ : Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) (β ⊕ (Fin n → Bool) × γ)}
    {Y₁' : ProbOracleComp (ClosedPorts V) (β ⊕ (Fin n → Bool) × γ)}
    (hC₁ : RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι Y₁ Y₁')
    {Y₂ : (Fin n → Bool) → γ → Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) β}
    {Y₂' : (Fin n → Bool) → γ → ProbOracleComp (ClosedPorts V) β}
    (hC₂ : ∀ t c, RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι (Y₂ t c) (Y₂' t c))
    (hD₂ : ∀ t c, DBLocal L q (Y₂' t c))
    (ψ : EuclideanSpace ℂ (ClosedDev W Ref)) (hψ : ‖ψ‖ = 1)
    (f : β → ℝ) (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    |∑ b, f b * ((ProbOracleComp.runWith (closedHandler V)
        (Y₁' >>= Sum.elim pure
          (fun p => recordFirstHitStep L rec hrec recEnc p.1 fun _ => Y₂' p.1 p.2))
        (pureDeviceState (embedVec (OracleLayout.DBLayout.devEmb Ref L ι) ψ)
          ((norm_embedVec ψ).trans hψ))).map Prod.fst b).toReal -
      (Fintype.card (Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool)) : ℝ)⁻¹ *
        ∑ T, ∑ b, f b * ((ProbOracleComp.runWith (closedHandler W)
          (Y₁ T >>= Sum.elim pure (fun p => Y₂ p.1 p.2 T))
          (pureDeviceState ψ hψ)).map Prod.fst b).toReal| ≤ q * (8 * √(2 / 2 ^ n)) := by
  have h := abs_histMass_recordFirstHit_sub_pathMass_le hι rec hrec hrec_ι recEnc Ref
    hC₁ hC₂ hD₂ (PurifiedOracle.allPlus ψ) f hf0 hf1
  rw [OracleLayout.DBLayout.typedBridge_allPlus,
    histMass_eq_sum_runWith (V := V) _ _ ((norm_embedVec ψ).trans hψ),
    pathMass_allPlus_eq_expect (V := W) _ ψ hψ,
    PurifiedOracle.norm_allPlus] at h
  exact h.trans_eq (by rw [hψ, one_pow, mul_one])

end

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
