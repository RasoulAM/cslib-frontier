/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Planting
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bellare-Rogaway `BF-ROM` Reduction for Salted Full-Domain Hash

Proves the concrete `(P, T)`-`BF-ROM` security reductions for adaptive `q`-signing-query
(`EUF-CMA`) and key-only (`EUF-KOA`) salted Full-Domain Hash over any keyed trapdoor permutation
family `f : PK -> Equiv X X`, combining the target-planting coupling in
`CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Planting` with a full-transcript partition of winning
forgeries into unqueried and queried cases.

## Main results

* `Cslib.Crypto.AIROM.SaltedFDH.bfrom_saltedFdh_le`: concrete `(P, T)`-`BF-ROM` EUF-CMA bound
  `P / |Salt| + 1 / |X| + ((q + 1) * T) * Pr[saltedFdhTargetInvertGame]`.
* `Cslib.Crypto.AIROM.SaltedFDH.bfrom_saltedFdhKoa_le`: concrete `(P, T)`-`BF-ROM` EUF-KOA bound
  `P / |Salt| + 1 / |X| + T * Pr[saltedFdhKoaTargetInvertGame]`.
-/

namespace Cslib.Crypto.AIROM.SaltedFDH

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Slice Planting and Full-Transcript Partition -/

section Partition

variable {PK Salt M X State : Type}

private abbrev FdhAdv (PK Salt M X State : Type) :=
  SaltedFdhChallenge PK Salt X State →
    ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)

private def plantSlice [DecidableEq Salt] (a : Salt) (H0 : Salt × M → X) (h : M → X) :
    Salt × M → X :=
  fun p => if p.1 = a then h p.2 else H0 p

private theorem extend_eq_plantSlice [DecidableEq Salt] (a : Salt) (H0 : Salt × M → X)
    (h : M → X) :
    Function.extend (fun m : M => (a, m)) h H0 = plantSlice a H0 h := by
  funext ⟨a', m'⟩
  by_cases ha : a' = a
  · subst ha
    have hinj : Function.Injective (fun m : M => (a', m)) := fun _ _ hm => by simpa using hm
    simp [plantSlice, hinj.extend_apply]
  · have hnot : ¬ ∃ m : M, (a, m) = (a', m') := by
      rintro ⟨_, hm⟩
      cases hm
      exact ha rfl
    simp [plantSlice, ha, Function.extend_apply' _ _ _ hnot]

private structure FullState (M : Type) where
  seen : List M
  roList : List M

private def fullOracle [DecidableEq Salt] [DecidableEq M]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) :
    (Salt × M) → StateT (FullState M) ProbComp X :=
  fun (a', m) st =>
    if a' ≠ a then pure (H0 (a', m), st)
    else if m ∈ st.seen then pure (fwd pk (r m), st)
    else pure (fwd pk (r m), ⟨m :: st.seen, st.roList ++ [m]⟩)

private def fullLoop [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X)
    (B : FdhAdv PK Salt M X State) :
    ℕ → List M → Option (State × SaltedFdhSig Salt X) → FullState M →
      ProbComp (Option (M × FullState M))
  | rem, log, st, fs => do
    let (resp, fs') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩) (fullOracle fwd pk a H0 r)).run fs
    match resp with
    | .forge m sig =>
      if m ∉ log ∧ sig.salt = a ∧ fwd pk sig.preimage = fwd pk (r m) then
        return some (m, fs')
      else return none
    | .sign m st' =>
      match rem with
      | 0 => return none
      | rem' + 1 =>
        fullLoop fwd pk a H0 r B rem' (m :: log) (some (st', ⟨a, r m⟩))
          ⟨m :: fs'.seen, fs'.roList⟩

private theorem fullLoop_map_isSome [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X)
    (B : FdhAdv PK Salt M X State) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X)) (fs : FullState M),
      ProbComp.eval (Option.isSome <$> fullLoop (fun pk => f pk) pk a H0 r B rem log st fs) =
        ProbComp.eval ((saltedFdhLoop f pk a B rem log st).run fun x =>
          pure (plantSlice a H0 (fun m => f pk (r m)) x))
  | rem, log, st, fs => by
    rw [fullLoop, saltedFdhLoop, ProbComp.eval_map, ProbComp.eval_bind, run_bind,
      ProbComp.eval_bind]
    have hmap := runWith_map_state
      (fun q s => ProbComp.eval (fullOracle (fun pk => f pk) pk a H0 r q s))
      (fun q (_ : Unit) => ProbComp.eval
        (StateT.lift (pure (plantSlice a H0 (fun m => f pk (r m)) q)) ()))
      (fun _ => ()) (fun ⟨a', m⟩ s => by
        dsimp only [fullOracle, plantSlice, StateT.lift, pure, StateT.pure]
        by_cases ha : a' = a
        · subst ha
          by_cases hm : m ∈ s.seen <;> simp [hm, ProbComp.eval_pure, PMF.pure_map]
        · simp [ha, ProbComp.eval_pure, PMF.pure_map]) (B ⟨pk, a, st⟩) fs
    have hfst : (ProbComp.eval ((ProbOracleComp.runState (B ⟨pk, a, st⟩)
          (fullOracle (fun pk => f pk) pk a H0 r)).run fs)).map Prod.fst =
        ProbComp.eval ((B ⟨pk, a, st⟩).run fun x =>
          pure (plantSlice a H0 (fun m => f pk (r m)) x)) := by
      rw [eval_runState, ← show Prod.fst ∘ (fun z : _ × FullState M => (z.1, ())) = Prod.fst
        from rfl, ← PMF.map_comp, hmap, ← eval_runState, runState_lift, ProbComp.eval_map,
        PMF.map_comp]
      exact PMF.map_id _
    rw [← hfst, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨resp, fs'⟩ => ?_)
    dsimp only [Function.comp_def]
    cases resp with
    | forge m sig =>
      simp only [run_bind, run_query, run_pure, pure_bind, plantSlice, ↓reduceIte,
        ProbComp.eval_pure]
      by_cases hwin : m ∉ log ∧ sig.salt = a ∧ f pk sig.preimage = f pk (r m)
      · rw [ite_eq_left hwin, decide_eq_true hwin, ProbComp.eval_pure, PMF.pure_map]
        rfl
      · rw [ite_eq_right hwin, decide_eq_false hwin, ProbComp.eval_pure, PMF.pure_map]
        rfl
    | sign m st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [run_bind, run_query, pure_bind, plantSlice, ↓reduceIte, (f pk).symm_apply_apply]
        rw [← ProbComp.eval_map]
        exact fullLoop_map_isSome f pk a H0 r B rem' (m :: log) (some (st', ⟨a, r m⟩))
          ⟨m :: fs'.seen, fs'.roList⟩

private theorem fullLoop_unqueried_le [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X)
    (B : FdhAdv PK Salt M X State) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X)) (fs : FullState M),
      Pr[(fun o => match o with
          | none => false
          | some (m, fs') => decide (m ∉ fs'.seen)) <$>
          fullLoop fwd pk a H0 r B rem log st fs] ≤
        Pr[saltedFdhUnqueriedLoop fwd pk a H0 r B rem st fs.seen]
  | rem, log, st, fs => by
    rw [fullLoop, saltedFdhUnqueriedLoop, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_bind]
    have hsim := runWith_map_state
      (fun q s => ProbComp.eval (fullOracle fwd pk a H0 r q s))
      (fun q s => ProbComp.eval (saltedFdhSeenOracle fwd pk a H0 r q s))
      FullState.seen (fun ⟨a', m⟩ s => by
        dsimp only [fullOracle, saltedFdhSeenOracle]
        by_cases ha : a' = a
        · subst ha
          by_cases hm : m ∈ s.seen <;> simp [hm, ProbComp.eval_pure, PMF.pure_map]
        · simp [ha, ProbComp.eval_pure, PMF.pure_map]) (B ⟨pk, a, st⟩) fs
    rw [← eval_runState, ← eval_runState] at hsim
    rw [← hsim, PMF.bind_map, PMF.map_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨resp, fs'⟩ => ?_
    dsimp only [Function.comp_def]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge m sig =>
      dsimp only
      by_cases hwin : m ∉ log ∧ sig.salt = a ∧ fwd pk sig.preimage = fwd pk (r m)
      · rw [ite_eq_left hwin, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
        by_cases hm : m ∉ fs'.seen <;> simp [hm, hwin.2.2]
      · rw [ite_eq_right hwin]
        simp [ProbComp.eval_pure]
    | sign m st' =>
      cases rem with
      | zero => simp [ProbComp.eval_pure]
      | succ rem' =>
        have hrec := fullLoop_unqueried_le fwd pk a H0 r B rem' (m :: log)
          (some (st', ⟨a, r m⟩)) ⟨m :: fs'.seen, fs'.roList⟩
        rw [ProbComp.eval_map] at hrec
        exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hrec

private def fullToSim (i : ℕ) (fs : FullState M) : SaltedFdhSimState M :=
  ⟨fs.seen, fs.roList.length, fs.roList[i]?⟩

private theorem fullToSim_append (i : ℕ) (fs : FullState M) (m : M) :
    fullToSim i ⟨m :: fs.seen, fs.roList ++ [m]⟩ =
      match fs.roList[i]? with
      | some mt => ⟨m :: fs.seen, fs.roList.length + 1, some mt⟩
      | none => if fs.roList.length = i then ⟨m :: fs.seen, fs.roList.length + 1, some m⟩
        else ⟨m :: fs.seen, fs.roList.length + 1, none⟩ := by
  unfold fullToSim
  simp only [List.length_append, List.length_singleton]
  by_cases hlt : i < fs.roList.length
  · simp [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
  · have hge : fs.roList.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_eq_none hge, List.getElem?_append_right hge]
    by_cases heq : fs.roList.length = i
    · simp [heq]
    · have hlen : ([m] : List M).length ≤ i - fs.roList.length := by
        simp only [List.length_singleton]
        omega
      simp [heq, List.getElem?_eq_none hlen]

private theorem fullLoop_map_idx [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) (i : ℕ)
    (B : FdhAdv PK Salt M X State) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X)) (fs : FullState M),
      ProbComp.eval ((fun o => match o with
          | none => false
          | some (m, fs') => decide (fs'.roList[i]? = some m)) <$>
          fullLoop fwd pk a H0 r B rem log st fs) =
        ProbComp.eval (saltedFdhTrackLoop fwd pk a H0 r i B rem log st (fullToSim i fs))
  | rem, log, st, fs => by
    rw [fullLoop, saltedFdhTrackLoop, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_bind]
    have hsim := runWith_map_state
      (fun q s => ProbComp.eval (fullOracle fwd pk a H0 r q s))
      (fun q s => ProbComp.eval (saltedFdhTrackOracle fwd pk a H0 r i q s))
      (fullToSim i) (fun ⟨a', m⟩ s => by
        dsimp only [fullOracle, saltedFdhTrackOracle]
        by_cases ha : a' = a
        · subst ha
          by_cases hm : m ∈ s.seen
          · cases hget : s.roList[i]? <;>
              simp [fullToSim, hm, hget, ProbComp.eval_pure, PMF.pure_map]
          · have hstep := fullToSim_append i s m
            simp only [ne_eq, not_true_eq_false, hm, ↓reduceIte, ProbComp.eval_pure,
              PMF.pure_map, hstep]
            cases hget : s.roList[i]? with
            | some mt => simp [fullToSim, hm, hget]
            | none => by_cases heq : s.roList.length = i <;> simp [fullToSim, hm, hget, heq]
        · simp [ha, ProbComp.eval_pure, PMF.pure_map]) (B ⟨pk, a, st⟩) fs
    rw [← eval_runState, ← eval_runState] at hsim
    rw [← hsim, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨resp, fs'⟩ => ?_)
    dsimp only [Function.comp_def]
    cases resp with
    | forge m sig =>
      dsimp only
      by_cases hwin : m ∉ log ∧ sig.salt = a ∧ fwd pk sig.preimage = fwd pk (r m)
      · rw [ite_eq_left hwin, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
        simp [hwin, fullToSim]
      · rw [ite_eq_right hwin, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
        have hfalse : ¬ (m ∉ log ∧ sig.salt = a ∧ fwd pk sig.preimage = fwd pk (r m) ∧
            (fullToSim i fs').planted = some m) := fun h => hwin ⟨h.1, h.2.1, h.2.2.1⟩
        rw [decide_eq_false hfalse]
    | sign m st' =>
      cases rem with
      | zero => simp [ProbComp.eval_pure]
      | succ rem' =>
        rw [← ProbComp.eval_map]
        exact fullLoop_map_idx fwd pk a H0 r i B rem' (m :: log) (some (st', ⟨a, r m⟩))
          ⟨m :: fs'.seen, fs'.roList⟩

private theorem fullLoop_support_inv [DecidableEq Salt] [DecidableEq M] [DecidableEq X] {T : ℕ}
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X)
    {B : FdhAdv PK Salt M X State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X)) (fs : FullState M),
      (∀ u ∈ fs.seen, u ∈ log ∨ u ∈ fs.roList) →
      ∀ (m : M) (fs' : FullState M),
        some (m, fs') ∈ (ProbComp.eval (fullLoop fwd pk a H0 r B rem log st fs)).support →
        fs'.roList.length ≤ fs.roList.length + (rem + 1) * T ∧
          (m ∈ fs'.seen → m ∈ fs'.roList)
  | rem, log, st, fs, hinv, m, fs', hmem => by
    rw [fullLoop, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨resp, fs1⟩, h1, h2⟩ := hmem
    have hl1 : fs1.roList.length ≤ fs.roList.length + T :=
      measure_runState_le (cost := fun _ => 1) (hB ⟨pk, a, st⟩) (fullOracle fwd pk a H0 r)
        (fun s => s.roList.length) (fun ⟨a', m'⟩ s z hz => by
          dsimp only [fullOracle, StateT.run] at hz
          split_ifs at hz <;> simp_all [ProbComp.eval_pure]) fs (resp, fs1) h1
    have hinv1 : ∀ u ∈ fs1.seen, u ∈ log ∨ u ∈ fs1.roList :=
      runWith_invariant (fun q s => ProbComp.eval (fullOracle fwd pk a H0 r q s))
        (fun s => ∀ u ∈ s.seen, u ∈ log ∨ u ∈ s.roList) (fun ⟨a', m'⟩ s hs v s' hst => by
          dsimp only [fullOracle] at hst
          split_ifs at hst with ha hm
          · simp_all [ProbComp.eval_pure]
          · simp_all [ProbComp.eval_pure]
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hst
            rintro u hu
            rcases hst with ⟨rfl, rfl⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Or.inr (List.mem_append_right _ List.mem_cons_self)
            · exact (hs u hu').imp_right (List.mem_append_left _))
        (B ⟨pk, a, st⟩) fs hinv resp fs1 (eval_runState .. ▸ h1)
    cases resp with
    | forge m0 sig =>
      dsimp only at h2
      by_cases hwin : m0 ∉ log ∧ sig.salt = a ∧ fwd pk sig.preimage = fwd pk (r m0)
      · rw [ite_eq_left hwin] at h2
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq,
          Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨hl1.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left T (Nat.succ_pos rem)) _),
          fun hm => (hinv1 m hm).resolve_left hwin.1⟩
      · rw [ite_eq_right hwin] at h2
        simp [ProbComp.eval_pure] at h2
    | sign m0 st' =>
      cases rem with
      | zero => simp [ProbComp.eval_pure] at h2
      | succ rem' =>
        have hinv2 : ∀ u ∈ m0 :: fs1.seen, u ∈ m0 :: log ∨ u ∈ fs1.roList := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Or.inl List.mem_cons_self
          · exact (hinv1 u hu').imp_left (List.mem_cons_of_mem m0)
        have ⟨hl2, hm2⟩ := fullLoop_support_inv fwd pk a H0 r hB rem' (m0 :: log)
          (some (st', ⟨a, r m0⟩)) ⟨m0 :: fs1.seen, fs1.roList⟩ hinv2 m fs' h2
        refine ⟨hl2.trans ((Nat.add_le_add_right hl1 _).trans_eq (by ring)), hm2⟩

private theorem prob_plant_le_unqueried_add_sum_track
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X] {q T : ℕ}
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X)
    {B : FdhAdv PK Salt M X State} (hB : ∀ c, (B c).IsQueryBounded T) :
    Pr[(saltedFdhLoop f pk a B q [] none).run fun x =>
        pure (plantSlice a H0 (fun m => f pk (r m)) x)] ≤
      Pr[saltedFdhUnqueriedLoop (fun pk => f pk) pk a H0 r B q none []] +
        ∑ i : Fin ((q + 1) * T),
          Pr[saltedFdhTrackLoop (fun pk => f pk) pk a H0 r i.val B q [] none ⟨[], 0, none⟩] := by
  let μ := ProbComp.eval (fullLoop (fun pk => f pk) pk a H0 r B q [] none ⟨[], []⟩)
  let pUnq : Option (M × FullState M) → Bool := fun o =>
    match o with | none => false | some (m, fs') => decide (m ∉ fs'.seen)
  let pIdx (i : Fin ((q + 1) * T)) : Option (M × FullState M) → Bool := fun o =>
    match o with | none => false | some (m, fs') => decide (fs'.roList[i.val]? = some m)
  have hsub : Option.isSome ⁻¹' {true} ∩ μ.support ⊆
      pUnq ⁻¹' {true} ∪ ⋃ i ∈ (Finset.univ : Finset (Fin ((q + 1) * T))), pIdx i ⁻¹' {true} := by
    rintro (_ | ⟨m, fs'⟩) ⟨ho, hsupp⟩
    · simp at ho
    · by_cases hm : m ∈ fs'.seen
      · have ⟨hlen, hro⟩ := fullLoop_support_inv (fun pk => f pk) pk a H0 r hB q [] none
          ⟨[], []⟩ (by simp) m fs' hsupp
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hro hm)
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨k, lt_of_lt_of_le hk (by simpa using hlen)⟩,
          Finset.mem_univ _, by simp [pIdx, List.getElem?_eq_getElem hk, hget]⟩)
      · exact Or.inl (by simp [pUnq, hm])
  have hreal : (μ.toOuterMeasure (Option.isSome ⁻¹' {true})).toReal ≤
      (μ.toOuterMeasure (pUnq ⁻¹' {true})).toReal +
        ∑ i : Fin ((q + 1) * T), (μ.toOuterMeasure (pIdx i ⁻¹' {true})).toReal := by
    ennreal_to_real using
      (Probability.PMF.toOuterMeasure_congr_on_support μ (s := Option.isSome ⁻¹' {true})
        (t := Option.isSome ⁻¹' {true} ∩ μ.support) fun _ hs => by simp [hs]).trans_le
        ((MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le ..).trans
          (add_le_add_right (MeasureTheory.measure_biUnion_finset_le Finset.univ _) _)))
  have hmap (g : Option (M × FullState M) → Bool) :
      (μ.toOuterMeasure (g ⁻¹' {true})).toReal =
        Pr[g <$> fullLoop (fun pk => f pk) pk a H0 r B q [] none ⟨[], []⟩] := by
    rw [ProbComp.eval_map, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hwin := hmap Option.isSome
  rw [fullLoop_map_isSome f pk a H0 r B q [] none ⟨[], []⟩] at hwin
  have hunq := (hmap pUnq).trans_le
    (fullLoop_unqueried_le (fun pk => f pk) pk a H0 r B q [] none ⟨[], []⟩)
  have hidx (i : Fin ((q + 1) * T)) := (hmap (pIdx i)).trans (congrArg
    (fun ν : PMF Bool => (ν true).toReal)
    (fullLoop_map_idx (fun pk => f pk) pk a H0 r i.val B q [] none ⟨[], []⟩))
  simp_rw [fullToSim, List.length_nil, List.getElem?_nil] at hidx
  linarith [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hidx i]

private theorem goodSalt_reparam_eq [Fintype Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X] {P q : ℕ}
    (f : PK → X ≃ X) (O : BitFixingOracle (Salt × M) X P)
    (B : FdhAdv PK Salt M X State) (pk : PK) (a : Salt) (ha : a ∉ O.fixed.image Prod.fst) :
    ∑ H : Salt × M → X, (O.toPMF H).toReal *
      Pr[(saltedFdhLoop f pk a B q [] none).run fun x => pure (H x)] =
      ∑ H0 : Salt × M → X, (O.toPMF H0).toReal *
        ∑ r : M → X, (uniformOracle M X r).toReal *
          Pr[(saltedFdhLoop f pk a B q [] none).run fun x =>
            pure (plantSlice a H0 (fun m => f pk (r m)) x)] := by
  have h1 := congrArg (fun ν : PMF Bool => (ν true).toReal)
    (O.toPMF_bind_bind_extend (e := fun m : M => (a, m))
      (fun _ _ h => by simpa using h)
      (fun m hm => ha (Finset.mem_image.mpr ⟨(a, m), hm, rfl⟩))
      fun H => ProbComp.eval ((saltedFdhLoop f pk a B q [] none).run fun x => pure (H x))).symm
  have hreparam (H0 : Salt × M → X) :
      (uniformOracle M X).bind (fun h => ProbComp.eval ((saltedFdhLoop f pk a B q [] none).run
        fun x => pure (plantSlice a H0 h x))) =
      (uniformOracle M X).bind (fun r => ProbComp.eval ((saltedFdhLoop f pk a B q [] none).run
        fun x => pure (plantSlice a H0 (fun m => f pk (r m)) x))) :=
    (Probability.PMF.uniformOfFintype_bind_equiv
      (Equiv.arrowCongr (Equiv.refl M) (f pk)) _).symm
  simp_rw [extend_eq_plantSlice, hreparam] at h1
  simpa only [Probability.PMF.bind_apply_toReal] using h1

private theorem goodSalt_term_le [Fintype Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X] {P q T : ℕ}
    (f : PK → X ≃ X) (O : BitFixingOracle (Salt × M) X P)
    {B : FdhAdv PK Salt M X State} (hB : ∀ c, (B c).IsQueryBounded T) (pk : PK) (a : Salt)
    (ha : a ∉ O.fixed.image Prod.fst) :
    ∑ H : Salt × M → X, (O.toPMF H).toReal *
      Pr[(saltedFdhLoop f pk a B q [] none).run fun x => pure (H x)] ≤
      1 / (Fintype.card X : ℝ) +
        ∑ H0 : Salt × M → X, (O.toPMF H0).toReal *
          ∑ r : M → X, (uniformOracle M X r).toReal *
            ((Fintype.card X : ℝ)⁻¹ * ∑ y : X, ∑ i : Fin ((q + 1) * T),
              Pr[saltedFdhSimLoop (fun pk => f pk) pk a H0 r y i.val B q none ⟨[], 0, none⟩]) := by
  rw [goodSalt_reparam_eq f O B pk a ha,
    show 1 / (Fintype.card X : ℝ) = (∑ H0, (O.toPMF H0).toReal) * (1 / (Fintype.card X : ℝ)) by
      rw [Probability.PMF.sum_toReal, one_mul],
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun H0 _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (prob_plant_le_unqueried_add_sum_track f pk a H0 r hB) ENNReal.toReal_nonneg).trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  refine add_le_add (expected_saltedFdhUnqueriedLoop_le f pk a H0 q B) ?_
  have hsw1 : ∑ r : M → X, (uniformOracle M X r).toReal * ∑ i : Fin ((q + 1) * T),
        Pr[saltedFdhTrackLoop (fun pk => f pk) pk a H0 r i.val B q [] none ⟨[], 0, none⟩] =
      ∑ i : Fin ((q + 1) * T), ∑ r : M → X, (uniformOracle M X r).toReal *
        Pr[saltedFdhTrackLoop (fun pk => f pk) pk a H0 r i.val B q [] none ⟨[], 0, none⟩] := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  refine hsw1.trans_le ((Finset.sum_le_sum fun i _ =>
    expected_saltedFdhTrackLoop_le_simLoop f pk a H0 q i.val B).trans_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

private theorem targetInvert_pk_step [Fintype Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X] {P q T : ℕ}
    (hQ : 0 < (q + 1) * T) (fwd : PK → X → X) (O : BitFixingOracle (Salt × M) X P)
    (B : FdhAdv PK Salt M X State) (pk : PK) :
    (((q + 1) * T : ℕ) : ℝ) *
        ∑ y : X, (Fintype.card X : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ H0 : Salt × M → X, (O.toPMF H0).toReal *
            ∑ r : M → X, (uniformOracle M X r).toReal *
              ∑ i : Fin ((q + 1) * T), (((q + 1) * T : ℕ) : ℝ)⁻¹ *
                Pr[saltedFdhSimLoop fwd pk a H0 r y i.val B q none ⟨[], 0, none⟩] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H0 : Salt × M → X, (O.toPMF H0).toReal *
          ∑ r : M → X, (uniformOracle M X r).toReal *
            ((Fintype.card X : ℝ)⁻¹ * ∑ y : X, ∑ i : Fin ((q + 1) * T),
              Pr[saltedFdhSimLoop fwd pk a H0 r y i.val B q none ⟨[], 0, none⟩]) := by
  have hQne : (((q + 1) * T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hterm (y : X) (a : Salt) :
      ∑ H0 : Salt × M → X, (O.toPMF H0).toReal *
          ∑ r : M → X, (uniformOracle M X r).toReal *
            ∑ i : Fin ((q + 1) * T), (((q + 1) * T : ℕ) : ℝ)⁻¹ *
              Pr[saltedFdhSimLoop fwd pk a H0 r y i.val B q none ⟨[], 0, none⟩] =
        (((q + 1) * T : ℕ) : ℝ)⁻¹ * ∑ H0 : Salt × M → X, (O.toPMF H0).toReal *
          ∑ r : M → X, (uniformOracle M X r).toReal * ∑ i : Fin ((q + 1) * T),
            Pr[saltedFdhSimLoop fwd pk a H0 r y i.val B q none ⟨[], 0, none⟩] := by
    simp_rw [← Finset.mul_sum, mul_left_comm (uniformOracle M X _).toReal, ← Finset.mul_sum,
      mul_left_comm (O.toPMF _).toReal, ← Finset.mul_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  have hcancel : (((q + 1) * T : ℕ) : ℝ) * (Fintype.card X : ℝ)⁻¹ * (Fintype.card Salt : ℝ)⁻¹ *
      (((q + 1) * T : ℕ) : ℝ)⁻¹ = (Fintype.card Salt : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ := by
    rw [mul_assoc, mul_assoc, mul_left_comm (((q + 1) * T : ℕ) : ℝ),
      mul_left_comm (((q + 1) * T : ℕ) : ℝ), mul_inv_cancel₀ hQne, mul_one, mul_comm]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hcancel, mul_assoc, Finset.sum_comm, Finset.mul_sum]
  refine congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H0 _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine congrArg ((O.toPMF H0).toReal * ·) ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]

private theorem targetInvertGame_succ_eq [Fintype PK] [Nonempty PK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X] {P q T : ℕ}
    (fwd : PK → X → X) (O : BitFixingOracle (Salt × M) X P) (B : FdhAdv PK Salt M X State) :
    (((q + 1) * T : ℕ) : ℝ) * (Game.succProbability (saltedFdhTargetInvertGame fwd q T O B) : ℝ) =
      (Fintype.card PK : ℝ)⁻¹ * ∑ pk : PK, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H0 : Salt × M → X, (O.toPMF H0).toReal *
          ∑ r : M → X, (uniformOracle M X r).toReal *
            ((Fintype.card X : ℝ)⁻¹ * ∑ y : X, ∑ i : Fin ((q + 1) * T),
              Pr[saltedFdhSimLoop fwd pk a H0 r y i.val B q none ⟨[], 0, none⟩]) := by
  by_cases hQ : 0 < (q + 1) * T
  · have : Nonempty (Fin ((q + 1) * T)) := ⟨⟨0, hQ⟩⟩
    rw [Game.coe_succProbability, saltedFdhTargetInvertGame, dite_eq_left hQ]
    simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_fin]
    rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
    simp_rw [targetInvert_pk_step hQ fwd O B]
  · have hQ0 : (q + 1) * T = 0 := Nat.eq_zero_of_not_pos hQ
    have : IsEmpty (Fin ((q + 1) * T)) := hQ0 ▸ inferInstance
    simp [hQ0]

private theorem bfrom_saltedFdh_split [Fintype PK] [Nonempty PK]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X] {P q : ℕ}
    (f : PK → X ≃ X) (O : BitFixingOracle (Salt × M) X P) (B : FdhAdv PK Salt M X State) :
    (Game.succProbability (bfromGame O (saltedFdhExp f q) B) : ℝ) =
      (Fintype.card PK : ℝ)⁻¹ * ∑ pk : PK, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : Salt × M → X, (O.toPMF H).toReal *
          Pr[(saltedFdhLoop f pk a B q [] none).run fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedFdhExp, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun pk _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring)

end Partition

/-! ### Main `BF-ROM` Security Theorems -/

/-- **BF-ROM Salted FDH EUF-CMA Reduction.** Against any `P`-bit-fixing oracle `O` on
`Salt x M -> X` and any keyed trapdoor permutation family `f : PK -> Equiv X X`, every adaptive
`q`-signing-query adversary `B` making at most `T` random-oracle queries per round forges in
`saltedFdhExp f q` with probability at most
`P / |Salt| + 1 / |X| + ((q + 1) * T) * Pr[saltedFdhTargetInvertGame]`. Handles `P = 0`, `T = 0`,
and `q = 0` cleanly. -/
public theorem bfrom_saltedFdh_le {PK Salt M X State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    {P q T : ℕ} (f : PK → X ≃ X) (O : BitFixingOracle (Salt × M) X P)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedFdhExp f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card X : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (saltedFdhTargetInvertGame (fun pk => f pk) q T O B) : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  let simTerm (pk : PK) (a : Salt) : ℝ :=
    ∑ H0 : Salt × M → X, (O.toPMF H0).toReal *
      ∑ r : M → X, (uniformOracle M X r).toReal *
        ((Fintype.card X : ℝ)⁻¹ * ∑ y : X, ∑ i : Fin ((q + 1) * T),
          Pr[saltedFdhSimLoop (fun pk => f pk) pk a H0 r y i.val B q none ⟨[], 0, none⟩])
  have hterm (pk : PK) (a : Salt) :
      (∑ H : Salt × M → X, (O.toPMF H).toReal *
          Pr[(saltedFdhLoop f pk a B q [] none).run fun x => pure (H x)]) ≤
        (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card X : ℝ) + simTerm pk a := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have hle1 : (∑ H : Salt × M → X, (O.toPMF H).toReal *
          Pr[(saltedFdhLoop f pk a B q [] none).run fun x => pure (H x)]) ≤ 1 :=
        (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)
      have hnn : 0 ≤ simTerm pk a := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)))
      linarith [show (0 : ℝ) ≤ 1 / (Fintype.card X : ℝ) by positivity]
    · rw [ite_eq_right ha, zero_add]
      exact goodSalt_term_le f O hB pk a ha
  have hbad_le : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  have hS_ne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  have hPK_ne : (Fintype.card PK : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := PK)
  rw [bfrom_saltedFdh_split, targetInvertGame_succ_eq]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pk _ =>
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm pk a) (by positivity)).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_add, mul_add, inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul]))
    (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    ← mul_assoc, inv_mul_cancel₀ hPK_ne, one_mul]
  gcongr

/-- **BF-ROM Salted FDH Key-Only (`EUF-KOA`) Reduction.** Against any `P`-bit-fixing oracle `O`
and keyed trapdoor permutation family `f : PK -> Equiv X X`, every `T`-query key-only adversary
`B` forges in `saltedFdhKoaExp f` with probability at most
`P / |Salt| + 1 / |X| + T * Pr[saltedFdhKoaTargetInvertGame]`. -/
public theorem bfrom_saltedFdhKoa_le {PK Salt M X : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    {P T : ℕ} (f : PK → X ≃ X) (O : BitFixingOracle (Salt × M) X P)
    (B : PK × Salt → ProbOracleComp (fun _ : Salt × M => X) (M × SaltedFdhSig Salt X))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedFdhKoaExp f) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card X : ℝ) +
        (T : ℝ) *
          (Game.succProbability (saltedFdhKoaTargetInvertGame (fun pk => f pk) T O B) : ℝ) := by
  let B' : SaltedFdhChallenge PK Salt X Unit →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X Unit) :=
    fun c => B (c.pk, c.salt) >>= fun p => pure (.forge p.1 p.2)
  have heq : saltedFdhKoaExp f B = saltedFdhExp f 0 B' := by
    unfold saltedFdhKoaExp saltedFdhExp
    refine congrArg (_ >>= ·) (funext fun pk => congrArg (_ >>= ·) (funext fun a => ?_))
    rw [saltedFdhLoop]
    simp [B']
  have hB' : ∀ c, (B' c).IsQueryBounded T := fun c =>
    ((hB (c.pk, c.salt)).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  have hmain := bfrom_saltedFdh_le (q := 0) f O B' hB'
  rw [bfromGame_eq, ← heq, ← bfromGame_eq] at hmain
  simpa only [zero_add, one_mul, saltedFdhKoaTargetInvertGame, B'] using hmain

end Cslib.Crypto.AIROM.SaltedFDH
