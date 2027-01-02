/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Unified Parameterized Sector `BF-ROM` Engine for Salted Sector Encryption

This internal module proves oracle-parameterized `(P, T)`-`BF-ROM` `IND$-CPA` and left-vs-right
`IND-CPA` bounds (`bfrom_sectorRealRand_le`, `bfrom_sectorLR_le`) once over any slice `(X, R)`
equipped with an equivalence `e : (X -> R) ≃ (Tweak -> Sector L m)` and a mask-evaluation routine
`queryMask`, reusing `bfrom_slice_avg_le` and `bfrom_slice_avg_diff_le` from
`CslibFrontier.Crypto.Models.AIROM.SaltedSlice`.

Both the uncurried block-level `BF-ROM` bounds (`X = Tweak × Fin L`, `R = BitString m`) and the
curried sector-level `BF-ROM` bounds (`X = Tweak`, `R = Sector L m`) in
`CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Security` are direct instantiations.
-/

namespace Cslib.Crypto.AIROM.SaltedSectorEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Blind Simulation on a Curried Sector Slice -/

section BlindSector

variable {Tweak Req State : Type} {L m : ℕ}

private noncomputable def blindSectorLoop [DecidableEq Tweak] (sel : Req → Sector L m)
    (evalB : Option (State × Option (Sector L m)) → ProbComp ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (Sector L m)) →
      ProbOracleComp (fun _ : Tweak => Sector L m) Bool
  | 0, _, st => do
    match ← ProbOracleComp.sample (evalB st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← ProbOracleComp.sample (evalB st) with
    | .inr b => pure b
    | .inl (tw, req, st') =>
      if tw ∈ used then
        blindSectorLoop sel evalB r' used (some (st', none))
      else do
        let pad ← ProbOracleComp.query tw
        blindSectorLoop sel evalB r' (insert tw used)
          (some (st', some (fun i => sel req i + pad i)))

private noncomputable def idealSectorProbLoop [DecidableEq Tweak]
    (evalB : Option (State × Option (Sector L m)) → ProbComp ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (Sector L m)) → ProbComp Bool
  | 0, _, st => do
    match ← evalB st with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← evalB st with
    | .inr b => pure b
    | .inl (tw, _, st') =>
      if tw ∈ used then
        idealSectorProbLoop evalB r' used (some (st', none))
      else do
        let cs ← $ᵗ Sector L m
        idealSectorProbLoop evalB r' (insert tw used) (some (st', some cs))

private def sectorXorEquiv (v : Sector L m) : Sector L m ≃ Sector L m where
  toFun u i := v i + u i
  invFun u i := v i + u i
  left_inv u := funext fun i => BitString.add_cancel_left (v i) (u i)
  right_inv u := funext fun i => BitString.add_cancel_left (v i) (u i)

private theorem abs_cylinderAcc_query_sector_le [Fintype Tweak] [DecidableEq Tweak]
    (v : Sector L m) (J : Finset Tweak) (z : Tweak → Sector L m) {tw : Tweak} (htw : tw ∉ J)
    (p : Sector L m → ProbOracleComp (fun _ : Tweak => Sector L m) Bool)
    (q : Sector L m → ProbComp Bool)
    (h : ∀ u, |cylinderAcc (uniformOracle Tweak (Sector L m)) (insert tw J)
        (Function.update z tw u) (p u) -
        (1 / (Fintype.card (Sector L m) : ℝ) ^ (J.card + 1)) *
          Pr[q (sectorXorEquiv v u)]| ≤ 0) :
    |cylinderAcc (uniformOracle Tweak (Sector L m)) J z (ProbOracleComp.query tw >>= p) -
      (1 / (Fintype.card (Sector L m) : ℝ) ^ J.card) * Pr[($ᵗ Sector L m) >>= q]| ≤ 0 := by
  set R := Fintype.card (Sector L m)
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast Fintype.card_pos (α := Sector L m)
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr tw) >>= p) - _| ≤ 0
  rw [cylinderAcc_split_coord _ z htw, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
    ← Equiv.sum_comp (sectorXorEquiv v) (fun c => Pr[q c]), Finset.sum_div, Finset.mul_sum,
    show ∑ u, (1 / (R : ℝ) ^ J.card) * (Pr[q (sectorXorEquiv v u)] / (R : ℝ)) =
      ∑ u, (1 / (R : ℝ) ^ (J.card + 1)) * Pr[q (sectorXorEquiv v u)] from
      Finset.sum_congr rfl fun u _ => by
        rw [pow_succ, one_div, one_div, div_eq_mul_inv, mul_inv]
        ring, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun u _ => h u).trans_eq (by simp only [Finset.sum_const_zero]))

private theorem abs_cylinderAcc_blindSector_sub_ideal_le [Fintype Tweak] [DecidableEq Tweak]
    (sel : Req → Sector L m)
    (evalB : Option (State × Option (Sector L m)) → ProbComp ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (Sector L m)))
      (z : Tweak → Sector L m),
      |cylinderAcc (uniformOracle Tweak (Sector L m)) used z
          (blindSectorLoop sel evalB r used st) -
        (1 / (Fintype.card (Sector L m) : ℝ) ^ used.card) *
          Pr[idealSectorProbLoop evalB r used st]| ≤ 0
  | 0, used, st, z => by
    rw [blindSectorLoop, idealSectorProbLoop]
    refine abs_cylinderAcc_sample_sub_le _ used z _ _ _ fun resp => ?_
    cases resp with
    | inl _ => simp [cylinderAcc_pure_false]
    | inr b =>
      cases b
      · simp [cylinderAcc_pure_false]
      · simp only [cylinderAcc_pure_true, uniformOracle_cylinder_toReal, ProbComp.eval_pure,
          PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one, sub_self, abs_zero, le_rfl]
  | r' + 1, used, st, z => by
    rw [blindSectorLoop, idealSectorProbLoop]
    refine abs_cylinderAcc_sample_sub_le _ used z _ _ _ fun resp => ?_
    cases resp with
    | inr b =>
      cases b
      · simp [cylinderAcc_pure_false]
      · simp only [cylinderAcc_pure_true, uniformOracle_cylinder_toReal, ProbComp.eval_pure,
          PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one, sub_self, abs_zero, le_rfl]
    | inl p =>
      rcases p with ⟨tw, req, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact abs_cylinderAcc_blindSector_sub_ideal_le sel evalB r' used _ z
      · simp only [hmem, ↓reduceIte]
        refine abs_cylinderAcc_query_sector_le (sel req) used z hmem _ _ fun u => ?_
        have hstep := abs_cylinderAcc_blindSector_sub_ideal_le sel evalB r' (insert tw used)
          (some (st', some (sectorXorEquiv (sel req) u))) (Function.update z tw u)
        rw [Finset.card_insert_of_notMem hmem] at hstep
        exact hstep

private theorem blindSector_avg_map_eq_ideal {X R : Type}
    [Finite Tweak] [DecidableEq Tweak] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (e : (X → R) ≃ (Tweak → Sector L m)) (sel : Req → Sector L m)
    (evalB : Option (State × Option (Sector L m)) → ProbComp ((Tweak × Req × State) ⊕ Bool))
    (q : ℕ) :
    ∑ f : X → R, (uniformOracle X R f).toReal *
        Pr[(blindSectorLoop sel evalB q ∅ none).run fun tw => pure (e f tw)] =
      Pr[idealSectorProbLoop evalB q ∅ none] := by
  let _ := Fintype.ofFinite Tweak
  have hbase := abs_cylinderAcc_blindSector_sub_ideal_le sel evalB q ∅ none (fun _ _ _ => false)
  rw [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.card_empty,
    pow_zero, div_one, one_mul] at hbase
  have hmap : (uniformOracle X R).map e = uniformOracle Tweak (Sector L m) :=
    Probability.PMF.uniformOfFintype_map_equiv e
  have hsum := Probability.PMF.sum_map_mul (uniformOracle X R) e
    (fun g => Pr[(blindSectorLoop sel evalB q ∅ none).run fun tw => pure (g tw)])
  rw [hmap] at hsum
  exact hsum.symm.trans (sub_eq_zero.mp (abs_nonpos_iff.mp hbase))

end BlindSector

/-! ### Parameterized Key-Hit Latching, Decoupling, and `BF-ROM` Bounds -/

section ParameterizedBFROM

variable {Salt K Tweak X R Req State : Type} {L m : ℕ}

private noncomputable def hitLoop [DecidableEq Salt] [DecidableEq K] [DecidableEq Tweak]
    (e : (X → R) ≃ (Tweak → Sector L m)) (sel : Req → Sector L m) (H : Salt × K × X → R)
    (a : Salt) (k : K) (f : X → R)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (Sector L m)) → ProbComp Bool
  | 0, _, st => evalFlag H a k false (B (a, st)) fun _ => pure false
  | r' + 1, used, st => evalFlag H a k false (B (a, st)) fun resp =>
    match resp with
    | .inr _ => pure false
    | .inl (tw, req, st') =>
      if tw ∈ used then
        hitLoop e sel H a k f B r' used (some (st', none))
      else
        hitLoop e sel H a k f B r' (insert tw used)
          (some (st', some (fun i => sel req i + e f tw i)))

private theorem sum_hitLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] [DecidableEq Tweak]
    {T : ℕ} (e : (X → R) ≃ (Tweak → Sector L m)) (sel : Req → Sector L m)
    (H : Salt × K × X → R) (a : Salt) (f : X → R)
    {B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (Sector L m))),
      ∑ k : K, Pr[hitLoop e sel H a k f B r used st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, _, st => by
    simpa only [hitLoop, zero_add, one_mul] using
      sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, used, st => by
    refine (sum_evalFlag_le H a (hB (a, st))
      (fun k resp => match resp with
        | .inr _ => pure false
        | .inl (tw, req, st') =>
          if tw ∈ used then hitLoop e sel H a k f B r' used (some (st', none))
          else hitLoop e sel H a k f B r' (insert tw used)
            (some (st', some (fun i => sel req i + e f tw i))))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl p =>
      rcases p with ⟨tw, req, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact sum_hitLoop_le e sel H a f hB r' used _
      · simp only [hmem, ↓reduceIte]
        exact sum_hitLoop_le e sel H a f hB r' (insert tw used) _

private theorem abs_sectorRealLoop_plant_sub_blind
    [DecidableEq Salt] [DecidableEq K] [DecidableEq Tweak]
    (queryMask : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × X => R) (Sector L m))
    (e : (X → R) ≃ (Tweak → Sector L m))
    (hrun : ∀ (H : Salt × K × X → R) a k tw,
      (queryMask a k tw).run (fun x => pure (H x)) = pure (e (fun x => H (a, k, x)) tw))
    (sel : Req → Sector L m) (H : Salt × K × X → R) (f : X → R) (a : Salt) (k : K)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (Sector L m))),
      |Pr[(sectorRealLoop queryMask sel a k B r used st).run
            fun x => pure (plantOracle a k H f x)] -
        Pr[(blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x)) r used st).run
          fun tw => pure (e f tw)]| ≤
      Pr[hitLoop e sel H a k f B r used st]
  | 0, used, st => by
    let c : (Tweak × Req × State) ⊕ Bool →
        ProbOracleComp (fun _ : Salt × K × X => R) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have h0 : Pr[(blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x)) 0 used st).run
          fun tw => pure (e f tw)] = Pr[(B (a, st) >>= c).run fun x => pure (H x)] := by
      rw [blindSectorLoop, run_bind, run_sample, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp [c]))
    rw [sectorRealLoop, h0, hitLoop]
    exact abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c]
  | r' + 1, used, st => by
    let nextC (p : Tweak × Req × State) :=
      if p.1 ∈ used then (used, some (p.2.2, none))
      else (insert p.1 used, some (p.2.2, some (fun i => sel p.2.1 i + e f p.1 i)))
    let c1 : (Tweak × Req × State) ⊕ Bool →
        ProbOracleComp (fun _ : Salt × K × X => R) Bool
      | .inr b => pure b
      | .inl (tw, req, st') =>
        if tw ∈ used then sectorRealLoop queryMask sel a k B r' used (some (st', none))
        else queryMask a k tw >>= fun pad =>
          sectorRealLoop queryMask sel a k B r' (insert tw used)
            (some (st', some (fun i => sel req i + pad i)))
    let c2 : (Tweak × Req × State) ⊕ Bool →
        ProbOracleComp (fun _ : Salt × K × X => R) Bool
      | .inr b => pure b
      | .inl p => ProbOracleComp.sample <|
        (blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x)) r'
          (nextC p).1 (nextC p).2).run fun tw => pure (e f tw)
    have h0 : Pr[(blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x))
          (r' + 1) used st).run fun tw => pure (e f tw)] =
        Pr[(B (a, st) >>= c2).run fun x => pure (H x)] := by
      rw [blindSectorLoop, run_bind, run_sample, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
      cases resp with
      | inr b => simp [c2]
      | inl p => by_cases hmem : p.1 ∈ used <;> simp [c2, nextC, hmem]
    rw [sectorRealLoop, h0, hitLoop]
    refine abs_plant_step_le H f a k c1 c2 _ fun resp => ?_
    cases resp with
    | inr b => simp [c1, c2]
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simpa [c1, c2, nextC, hmem] using
          abs_sectorRealLoop_plant_sub_blind queryMask e hrun sel H f a k B r' used
            (some (p.2.2, none))
      · simpa [c1, c2, nextC, hmem, run_bind, hrun, plantOracle] using
          abs_sectorRealLoop_plant_sub_blind queryMask e hrun sel H f a k B r' (insert p.1 used)
            (some (p.2.2, some (fun i => sel p.2.1 i + e f p.1 i)))

private theorem sectorRandLoop_run_eq_ideal [DecidableEq Tweak]
    (H : Salt × K × X → R) (a : Salt)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (Sector L m))),
      (sectorRandLoop a B r used st).run (fun x => pure (H x)) =
        idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) r used st
  | 0, _, st => by
    rw [sectorRandLoop, idealSectorProbLoop, run_bind]
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp)
  | r' + 1, used, st => by
    rw [sectorRandLoop, idealSectorProbLoop, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr b => simp
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simp only [hmem, ↓reduceIte]
        exact sectorRandLoop_run_eq_ideal H a B r' used _
      · simp only [hmem, ↓reduceIte, run_bind, run_sample]
        exact congrArg (_ >>= ·) (funext fun _ => sectorRandLoop_run_eq_ideal H a B r' _ _)

private theorem bfrom_sectorReal_eq_avg
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq Tweak] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P q : ℕ}
    (queryMask : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × X => R) (Sector L m))
    (O : BitFixingOracle (Salt × K × X) R P) (sel : Req → Sector L m)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    Pr[bfromGame O (sectorRealExp queryMask sel q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(sectorRealLoop queryMask sel a k B q ∅ none).run fun x => pure (H x)] := by
  simp_rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal, sectorRealExp,
    run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

private theorem bfrom_sectorRand_eq_avg
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq Tweak] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P q : ℕ} (O : BitFixingOracle (Salt × K × X) R P)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    Pr[bfromGame O (sectorRandExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) q ∅ none] := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  simp_rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal, sectorRandExp,
    run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [sectorRandLoop_run_eq_ideal H a B q ∅ none]
  have hK_ne : (Fintype.card K : ℝ) ≠ 0 := hK.ne'
  field_simp [hK_ne]

/-- Unified parameterized `BF-ROM` `IND$-CPA` bound valid for any slice `(X, R)` equivalent to
`Tweak -> Sector L m`. -/
public theorem bfrom_sectorRealRand_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Finite Tweak] [DecidableEq Tweak] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P q T : ℕ}
    (queryMask : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × X => R) (Sector L m))
    (e : (X → R) ≃ (Tweak → Sector L m))
    (hrun : ∀ (H : Salt × K × X → R) a k tw,
      (queryMask a k tw).run (fun x => pure (H x)) = pure (e (fun x => H (a, k, x)) tw))
    (O : BitFixingOracle (Salt × K × X) R P)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Sector L m × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (sectorRealExp queryMask id q) B)
      (bfromGame O (sectorRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_sectorReal_eq_avg queryMask O id B, bfrom_sectorRand_eq_avg O B,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  simpa only [add_zero] using bfrom_slice_avg_le O
    (fun a k H => Pr[(sectorRealLoop queryMask id a k B q ∅ none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindSectorLoop id (fun c => (B (a, c)).run fun x => pure (H x))
      q ∅ none).run fun tw => pure (e f tw)])
    (fun a k H f => Pr[hitLoop e id H a k f B q ∅ none])
    (fun a H => Pr[idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) q ∅ none])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => abs_sectorRealLoop_plant_sub_blind queryMask e hrun id H f a k B q ∅ none)
    (fun a H f => sum_hitLoop_le e id H a f hB q ∅ none)
    (err := 0) (fun a H => by
      rw [blindSector_avg_map_eq_ideal e id (fun c => (B (a, c)).run fun x => pure (H x)) q,
        sub_self, abs_zero])

/-- Unified parameterized `BF-ROM` left-vs-right `IND-CPA` bound valid for any slice `(X, R)`
equivalent to `Tweak -> Sector L m`. -/
public theorem bfrom_sectorLR_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Finite Tweak] [DecidableEq Tweak] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P q T : ℕ}
    (queryMask : Salt → K → Tweak →
      ProbOracleComp (fun _ : Salt × K × X => R) (Sector L m))
    (e : (X → R) ≃ (Tweak → Sector L m))
    (hrun : ∀ (H : Salt × K × X → R) a k tw,
      (queryMask a k tw).run (fun x => pure (H x)) = pure (e (fun x => H (a, k, x)) tw))
    (O : BitFixingOracle (Salt × K × X) R P)
    (B : StateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R)
        ((Tweak × (Sector L m × Sector L m) × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (sectorRealExp queryMask Prod.fst q) B)
      (bfromGame O (sectorRealExp queryMask Prod.snd q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_sectorReal_eq_avg queryMask O Prod.fst B,
    bfrom_sectorReal_eq_avg queryMask O Prod.snd B,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  simpa only [add_zero, Bool.false_eq_true, ↓reduceIte] using bfrom_slice_avg_diff_le O
    (fun side a k H => Pr[(sectorRealLoop queryMask (if side then Prod.snd else Prod.fst)
      a k B q ∅ none).run fun x => pure (H x)])
    (fun side a _ H f => Pr[(blindSectorLoop (if side then Prod.snd else Prod.fst)
      (fun c => (B (a, c)).run fun x => pure (H x)) q ∅ none).run fun tw => pure (e f tw)])
    (fun side a k H f => Pr[hitLoop e (if side then Prod.snd else Prod.fst) H a k f B q ∅ none])
    (fun _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun side a k H f => abs_sectorRealLoop_plant_sub_blind queryMask e hrun
      (if side then Prod.snd else Prod.fst) H f a k B q ∅ none)
    (budget := 2 * (((q + 1) * T : ℕ) : ℝ))
    (fun a H f => by
      rw [Finset.sum_add_distrib]
      have hL := sum_hitLoop_le e Prod.fst H a f hB q ∅ none
      have hR := sum_hitLoop_le e Prod.snd H a f hB q ∅ none
      exact (add_le_add hL hR).trans_eq (two_mul _).symm)
    (err := 0) (fun a _ H => by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [blindSector_avg_map_eq_ideal e Prod.fst _ q,
        blindSector_avg_map_eq_ideal e Prod.snd _ q, sub_self, abs_zero])

end ParameterizedBFROM

end Cslib.Crypto.AIROM.SaltedSectorEnc
