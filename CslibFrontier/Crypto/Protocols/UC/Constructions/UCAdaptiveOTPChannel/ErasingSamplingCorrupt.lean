/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSampling
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.CorruptSyncSim
import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Internal
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Corruption tracking for `bhOTPSimSampled`

Internal facts relating the corruption set simulated by `bhOTPSimSampled` to the one held by the
`fsmtGroupAdaptive` router, under `Cslib.Crypto.Protocols.UC.BHSimSampledInternal`. Privately
imported by `UCAdaptiveOTPChannel.ErasingSamplingComposition`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.BHSimSampledInternal

open AdaptiveCompositionInternal (corrupted_of_mem_support_adaptiveRouter_handle)

private theorem bhFinishSenderWord_corrupted (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (s : BHState) : (bhFinishSenderWord F desc s).corrupted = s.corrupted := by
  unfold bhFinishSenderWord
  grind

private theorem bhDeliverB_corrupted (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (w : List Bool) (s : BHState) :
    (bhDeliverB F desc w s).corrupted = s.corrupted := by
  unfold bhDeliverB
  grind

private theorem bhDeliverCWord_corrupted (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (w : List Bool) (s : BHState) :
    (bhDeliverCWord F desc w s).corrupted = s.corrupted := by
  unfold bhDeliverCWord
  grind

private theorem bhRecvStepSampled_corrupted (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (s : BHState) {p : Option (List Bool) × BHState}
    (hp : p ∈ (bhRecvStepSampled F κ desc s).eval.support) :
    p.2.corrupted = s.corrupted := by
  unfold bhRecvStepSampled bhRecvDeriveSampled at hp
  cases hd : s.deliveredA <;> simp only [hd] at hp <;> split_ifs at hp <;> supp_cases hp <;> rfl

/-- Synchronization keeps the simulated corruption set. -/
private theorem bhSimSyncSampled_corrupted_eq (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (st st₁ : BHSimState)
    (h : st₁ ∈ OracleComp.support (bhSimSyncSampled F κ desc st)) :
    st₁.bh.corrupted = st.bh.corrupted := by
  unfold bhSimSyncSampled at h
  supp_cases h with ⟨_, -, bh₁, h1, bh₂, h2, h3⟩
  have hc1 : bh₁.corrupted = st.bh.corrupted := by
    supp_cases h1 [bhSimSyncSenderSampled] <;> rfl
  have hc2 : bh₂.corrupted = bh₁.corrupted := by
    supp_cases h2 [bhSimSyncRecvSampled, ProbOracleComp.support_sample]
    · exact bhRecvStepSampled_corrupted F κ desc bh₁ ‹_›
    · rfl
  rw [← hc1, ← hc2]
  supp_cases h3 [bhSimSyncDeliverSampled] <;> simp [bhFinishSenderWord_corrupted]

/-- An activation adds at most the party it is asked to corrupt. -/
private theorem bhSimBodySampled_corrupted (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState)
    {y : AdaptiveNetR (List Bool) BHNetR BHView × BHSimState}
    (hy : y ∈ OracleComp.support (bhSimBodySampled F κ desc q st)) :
    ∀ i ∈ y.2.bh.corrupted, i ∈ st.bh.corrupted ∨ q = .corrupt i := by
  rcases q with ⟨i, x⟩ | i | _ | w | _ | w | _ | w
  · supp_cases hy [bhSimBodySampled, ProbOracleComp.support_sample] with ⟨_, p, hp, rfl⟩ | ⟨_, rfl⟩
    · split_ifs at hp
      · cases x <;> unfold bhSenderStepSampled at hp <;> dsimp only at hp <;> try split_ifs at hp
        all_goals
          supp_cases hp
          simp [bhFinishSenderWord_corrupted]
      · simp [bhRecvStepSampled_corrupted F κ desc _ hp]
    · simp
  · supp_cases hy [bhSimBodySampled] <;> dsimp only <;> grind
  · supp_cases hy [bhSimBodySampled]
    grind
  · supp_cases hy [bhSimBodySampled, ProbOracleComp.support_sample] with ⟨p, hp, rfl⟩
    unfold bhDeliverASampled bhRecvDeriveSampled at hp
    dsimp only at hp
    split_ifs at hp <;> supp_cases hp <;> simp
  · supp_cases hy [bhSimBodySampled]
    grind
  · supp_cases hy [bhSimBodySampled] <;> grind [bhDeliverB_corrupted]
  · supp_cases hy [bhSimBodySampled]
    grind
  · unfold bhSimBodySampled bhSimDeliverCSampled at hy
    cases hd : (bhDeliverCWord F desc w st.bh).delivered <;>
      supp_cases hy [hd] <;> grind [bhDeliverCWord_corrupted]

/-- The body queries `.corrupt i` only while answering `.corrupt i`. -/
theorem queriesSatisfy_bhSimBodySampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState) :
    ProbOracleComp.QueriesSatisfy (fun q' => ∀ i, q' = .corrupt i → q = .corrupt i)
      (bhSimBodySampled F κ desc q st) := by
  rcases q with ⟨i, x⟩ | i | _ | w | _ | w | _ | w <;>
    simp only [bhSimBodySampled, bhSimDeliverCSampled]
  all_goals
    repeat' first
      | exact .pure _
      | exact ProbOracleComp.QueriesSatisfy.sample _
      | exact ProbOracleComp.QueriesSatisfy.query (by simp)
      | refine .bind ?_ fun _ => ?_
      | split

/-- Synchronization never queries `.corrupt`. -/
theorem queriesSatisfy_bhSimSyncSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState) :
    ProbOracleComp.QueriesSatisfy (fun q' => ∀ i, q' = .corrupt i → q = .corrupt i)
      (bhSimSyncSampled F κ desc st) := by
  unfold bhSimSyncSampled bhSimSyncSenderSampled bhSimSyncRecvSampled bhSimSyncDeliverSampled
  repeat' first
    | exact .pure _
    | exact ProbOracleComp.QueriesSatisfy.sample _
    | exact ProbOracleComp.QueriesSatisfy.query (by simp)
    | refine .bind ?_ fun _ => ?_
    | split

/-- Against the `fsmtGroupAdaptive` router, every activation keeps the simulated corruption set
inside the router's, and `.corrupt i` leaves `i` corrupted there. -/
theorem bhOTPSimSampled_corrupted_subset (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ) (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState)
    (rs : AdaptiveRouterState ((fsmtGroupAdaptive F d).machine κ).State (Option (List Bool)) 2)
    (hJ : st.bh.corrupted ⊆ rs.corrupted) :
    ∀ r st' rs',
      ((r, st'), rs') ∈ (Machine.closeEval
        ((adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ (C₀ κ)).runFrom
        (liftAdaptiveNet ((((bhOTPSimSampled F d C₀).machine κ).handle q).run st)) rs)).support →
      st'.bh.corrupted ⊆ rs'.corrupted ∧ ∀ i, q = .corrupt i → i ∈ rs'.corrupted := by
  intro r st' rs' hx
  have run {α : Type} {p : ProbOracleComp FsmtNetSpec α} {r y}
      (hy : y ∈ (Machine.closeEval ((adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ
        (C₀ κ)).runFrom (liftAdaptiveNet p) r)).support) :
      y.1 ∈ OracleComp.support p ∧ r.corrupted ⊆ y.2.corrupted :=
    ⟨fst_mem_support_of_runFrom_liftAdaptiveNet _ p r hy,
      (corrupted_of_runFrom_liftAdaptiveNet _ κ _ Finset.univ p
        (ProbOracleComp.QueriesSatisfy.of_forall (fun _ i _ => Finset.mem_univ i) p) r hy).1⟩
  obtain ⟨⟨st₁, rs₁⟩, h₁, h₂⟩ := mem_support_runFrom_liftAdaptiveNet_bind
    (p := bhSimSyncSampled F κ (d κ) { st with bh := bhSanitizeState F (d κ) st.bh })
    (f := bhSimBodySampled F κ (d κ) q) hx
  have hst₁ : st₁.bh.corrupted = st.bh.corrupted :=
    (bhSimSyncSampled_corrupted_eq F κ (d κ) _ st₁ (run h₁).1).trans rfl
  have hsub : st₁.bh.corrupted ⊆ rs'.corrupted :=
    (hst₁.subset.trans hJ).trans ((run h₁).2.trans (run h₂).2)
  have hq : ∀ i, q = .corrupt i → i ∈ rs'.corrupted := by
    rintro i rfl
    by_cases hi : i ∈ st₁.bh.corrupted
    · exact hsub hi
    · dsimp only [bhSimBodySampled] at h₂
      rw [ite_eq_right hi] at h₂
      obtain ⟨r, hr, h₃⟩ := mem_support_runFrom_liftAdaptiveNet_bind h₂
      have hr := corrupted_of_mem_support_adaptiveRouter_handle .adaptive _ κ _
        (.inr (.corrupt i)) _ hr
      exact (run h₃).2 (by simp [hr])
  exact ⟨fun i hi =>
    (bhSimBodySampled_corrupted F κ (d κ) q st₁ (run h₂).1 i hi).elim (hsub ·) (hq i), hq⟩

end Cslib.Crypto.Protocols.UC.BHSimSampledInternal
