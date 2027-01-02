/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
public import CslibFrontier.Languages.Probabilistic.RandomOracle.ImageCollision
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongeTable
import CslibFrontier.Languages.Probabilistic.RandomOracle.Birthday
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Lazy Sponge-State Collision Bound

Internal helper module proving that for any query cache `cache : List (KmacMsg Block L × Tag)` of
length at most `q`, two distinct cached messages collide under `absorbList fCh` (for uniform
`fCh : Unit ⊕ (Ch × Block) → Ch`) with probability at most `(q * L + 1).choose 2 / |Ch|`,
delegating the lazy birthday bound to
`Cslib.RandomOracle.toOuterMeasure_collision_memoize_uniform_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability
open scoped NNReal ENNReal Probability

section SpongeCollision

variable {Ch Block Tag : Type}

/-- For any query cache of length at most `q` over `KmacMsg Block L`, an image collision under
`m ↦ absorbList fCh m.blocks` for uniform `fCh` occurs with probability at most
`(q * L + 1).choose 2 / |Ch|`. -/
public theorem prob_hasImageCollision_absorb_le
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch] [Fintype Block] [DecidableEq Block]
    {L q : ℕ} (cache : List (KmacMsg Block L × Tag)) (hlen : cache.length ≤ q) :
    Pr[uniformOracle (Unit ⊕ (Ch × Block)) Ch,
        {fCh | RandomOracle.HasImageCollision (fun m => absorbList fCh m.blocks) cache}] ≤
      (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) := by
  classical
  let bss := (cache.map Prod.fst).dedup.map KmacMsg.blocks
  have hnd : bss.Nodup := (List.nodup_dedup _).map KmacMsg.blocks_injective
  have hlen_bss : bss.length ≤ q :=
    (List.length_map _).le.trans <|
      (List.dedup_sublist _).length_le.trans (by simpa using hlen)
  have hblocks : ∀ bs ∈ bss, bs.length ≤ L := fun _ hbs => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hbs
    exact m.blocks_length_le
  have hsub : {fCh : Unit ⊕ (Ch × Block) → Ch |
      RandomOracle.HasImageCollision (fun m => absorbList fCh m.blocks) cache} ⊆
      {fCh | ¬ (bss.map (absorbList fCh)).Nodup} := by
    intro fCh hcoll hnodup
    obtain ⟨m, hm, m', hm', hne, heq⟩ :=
      (RandomOracle.hasImageCollision_iff _ _).mp (Set.mem_ofPred_eq.mp hcoll)
    have hinj := (List.nodup_map_iff_inj_on hnd).mp hnodup
    exact hne <| KmacMsg.blocks_injective <| hinj m.blocks
      (List.mem_map_of_mem (List.mem_dedup.mpr hm)) m'.blocks
      (List.mem_map_of_mem (List.mem_dedup.mpr hm')) heq
  let μ := (OracleComp.interpret
    (memoize fun _ : Unit ⊕ (Ch × Block) => PMF.uniformOfFintype Ch) (evalMsgsM (Ch := Ch) bss)).run
      []
  have heq : (uniformOracle (Unit ⊕ (Ch × Block)) Ch).map (fun fCh => bss.map (absorbList fCh)) =
      μ.map Prod.fst := by
    have hm := RandomOracle.interpret_eq_memoize
      (fun _ : Unit ⊕ (Ch × Block) => PMF.uniformOfFintype Ch) (evalMsgsM (Ch := Ch) bss)
    rw [Probability.PMF.pi_uniformOfFintype, Probability.PMF.monad_bind_eq_bind] at hm
    simp_rw [← OracleComp.evalWith_eq_interpret, OracleComp.evalWith_pure_oracle,
      evalPure_evalMsgsM] at hm
    simpa only [uniformOracle, PMF.map, Function.comp_def] using hm
  have hmeas : (uniformOracle (Unit ⊕ (Ch × Block)) Ch).toOuterMeasure
        {fCh | ¬ (bss.map (absorbList fCh)).Nodup} = μ.toOuterMeasure {x | ¬ x.1.Nodup} := by
    have := congrArg (fun ν : PMF (List Ch) => ν.toOuterMeasure {ss | ¬ ss.Nodup}) heq
    simpa only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] using this
  have hmono : μ.toOuterMeasure {x | ¬ x.1.Nodup} ≤
      μ.toOuterMeasure {x | ¬ (x.2.map Prod.snd).Nodup} := by
    refine μ.toOuterMeasure_mono fun x ⟨hnn, hm⟩ hsnd => hnn ?_
    obtain ⟨hlen_eq, htab⟩ := evalMsgsM_mem_table bss hm
    refine List.nodup_iff_injective_getElem.mpr fun i j hij => Fin.ext ?_
    have hi : i.val < bss.length := by omega
    have hj : j.val < bss.length := by omega
    have h1 := htab (bss[i.val], x.1[i.val]) (List.mem_iff_getElem.mpr
      ⟨i.val, by simp [hlen_eq, hi], by simp⟩)
    have h2 := htab (bss[j.val], x.1[j.val]) (List.mem_iff_getElem.mpr
      ⟨j.val, by simp [hlen_eq, hj], by simp⟩)
    have h2' : lookupTable x.2 bss[j.val] = some x.1[i.val] := by simpa [hij.symm] using h2
    exact Fin.mk.inj (show (⟨i.val, hi⟩ : Fin bss.length) = ⟨j.val, hj⟩ from
      List.nodup_iff_injective_getElem.mp hnd (lookupTable_injective hsnd h1 h2'))
  have hbd : (uniformOracle (Unit ⊕ (Ch × Block)) Ch).toOuterMeasure
        {fCh | RandomOracle.HasImageCollision (fun m => absorbList fCh m.blocks) cache} ≤
      (((q * L + 1).choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card Ch : ℝ≥0∞) :=
    (MeasureTheory.measure_mono hsub).trans <| hmeas ▸ hmono.trans <|
      (RandomOracle.toOuterMeasure_collision_memoize_uniform_le
        (isQueryBounded_evalMsgsM (Ch := Ch) bss hblocks)).trans <|
        ENNReal.div_le_div_right (Nat.cast_le.mpr
          (Nat.choose_le_choose 2 (Nat.add_le_add_right (Nat.mul_le_mul_right L hlen_bss) 1))) _
  have htop : ((((q * L + 1).choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card Ch : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast] using ENNReal.toReal_mono htop hbd

end SpongeCollision

end Cslib.Crypto.AIROM.SaltedKMAC
