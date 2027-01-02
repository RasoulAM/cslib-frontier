/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.BelowCut
public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Watch
import Mathlib.Tactic.Positivity

/-!
# Event-B Forgery Preimage Hit Implications and Hybrid Watcher Bound

Proves that winning the hybrid salted WOTS game without triggering `hitBelowCut` forces the
target-watching program `hybridWatchProg` to observe a query hitting `k (i, r + 1)`, and bounds
`Pr[evalAgainstOracle O.toPMF (hybridWatchProg ...)] <= (2 * T + L * (w - 1)) / |X|` whenever
`not badVal O a k`.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- Any valid forgery on a coordinate below `cut` that avoids `hitBelowCut` yields a step `r`
where the `plantCut` chain misses `k (i, r)` while `H0` maps into `k (i, r + 1)`. -/
private theorem exists_preimg_hit_of_win {Salt X Msg : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) (cut : Fin L → ℕ)
    (enc : Msg → Fin L → Fin w) (m : Msg) (sig : Fin L → X)
    (i : Fin L) (hlt : (enc m i).val < cut i)
    (hver : wotsChain (plantAll H₀ a k) a i (enc m i).val (w - 1 - (enc m i).val) (sig i) =
      k (i, ⟨w - 1, Nat.sub_lt (Nat.zero_lt_of_lt (enc m i).isLt) Nat.one_pos⟩))
    (hnoA : hitBelowCut enc H₀ a k cut m sig = false) :
    ∃ r : Fin w, (enc m i).val ≤ r.val ∧
      ∃ hr : r.val + 1 < w,
        wotsChain (plantCut H₀ a k cut) a i (enc m i).val (r.val - (enc m i).val) (sig i) ≠
          k (i, r) ∧
        H₀ (a, i, r, wotsChain (plantCut H₀ a k cut) a i (enc m i).val
          (r.val - (enc m i).val) (sig i)) = k (i, ⟨r.val + 1, hr⟩) := by
  let z (t : ℕ) : X := wotsChain (plantAll H₀ a k) a i (enc m i).val (t - (enc m i).val) (sig i)
  have hw_lt : w - 1 < w := Nat.sub_lt (Nat.zero_lt_of_lt (enc m i).isLt) Nat.one_pos
  have hex : ∃ t : ℕ, (enc m i).val ≤ t ∧ ∃ ht : t < w, z t = k (i, ⟨t, ht⟩) :=
    ⟨w - 1, by omega, hw_lt, by simpa [z] using hver⟩
  let s : ℕ := Nat.find hex
  obtain ⟨hs_ge, hs_lt, hs_eq⟩ := Nat.find_spec hex
  have hs_min (t : ℕ) (h1 : (enc m i).val ≤ t) (h2 : t < s) (ht : t < w) :
      z t ≠ k (i, ⟨t, ht⟩) := fun heq => Nat.find_min hex h2 ⟨h1, ht, heq⟩
  have hchain_eq (H' : WotsDom Salt X L w → X)
      (hH' : ∀ r' : Fin w, ∀ v : X, v ≠ k (i, r') →
        H' (a, i, r', v) = plantAll H₀ a k (a, i, r', v))
      (d : ℕ) (hd : (enc m i).val + d ≤ s) :
      wotsChain H' a i (enc m i).val d (sig i) =
        wotsChain (plantAll H₀ a k) a i (enc m i).val d (sig i) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [wotsChain, wotsChain, ih (by omega)]
      split_ifs with hlt'
      · have hne := hs_min ((enc m i).val + d) (by omega) (by omega) hlt'
        simp only [z, Nat.add_sub_cancel_left] at hne
        exact hH' ⟨(enc m i).val + d, hlt'⟩ _ hne
      · rfl
  have hs_ge_cut : cut i ≤ s := by
    by_contra hlt_c
    have heq := hchain_eq H₀ (fun _ _ hne => by simp [plantAll, hne]) (s - (enc m i).val) (by omega)
    exact Bool.false_ne_true (hnoA.symm.trans
      (decide_eq_true ⟨i, ⟨s, hs_lt⟩, hs_ge, Nat.lt_of_not_ge hlt_c, heq.trans hs_eq⟩))
  let r : Fin w := ⟨s - 1, by omega⟩
  have hcut_eq : wotsChain (plantCut H₀ a k cut) a i (enc m i).val (r.val - (enc m i).val)
      (sig i) = z (s - 1) :=
    hchain_eq (plantCut H₀ a k cut) (fun _ _ hne => by simp [plantCut, plantAll, hne])
      (s - 1 - (enc m i).val) (by omega)
  have hr_ne : z (s - 1) ≠ k (i, r) := hs_min (s - 1) (by omega) (by omega) r.isLt
  have hstep_eq : z s = plantAll H₀ a k (a, i, r, z (s - 1)) := by
    have hs_sub : s - (enc m i).val = (s - 1 - (enc m i).val) + 1 := by omega
    rw [show z s = wotsChain (plantAll H₀ a k) a i (enc m i).val (s - (enc m i).val) (sig i)
      from rfl, hs_sub, wotsChain, dite_eq_left (by omega)]
    exact congrArg (fun idx => plantAll H₀ a k (a, i, idx, z (s - 1))) (Fin.ext (by
      change (enc m i).val + (s - 1 - (enc m i).val) = s - 1
      omega))
  refine ⟨r, Nat.le_sub_one_of_lt (lt_of_lt_of_le hlt hs_ge_cut), by change s - 1 + 1 < w; omega,
    hcut_eq ▸ hr_ne, ?_⟩
  rw [hcut_eq, show H₀ (a, i, r, z (s - 1)) = plantAll H₀ a k (a, i, r, z (s - 1)) by
    simp [plantAll, hr_ne], ← hstep_eq, hs_eq]
  exact congrArg (fun idx => k (i, idx)) (Fin.ext (by change s = s - 1 + 1; omega))

private theorem prob_watchTarget_wotsChainM_eq_one {Salt X : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) (cut : Fin L → ℕ)
    (i : Fin L) (start steps : ℕ) (x : X) (r : Fin w) (hr1 : start ≤ r.val)
    (hr2 : r.val < start + steps) (hr3 : r.val + 1 < w)
    (hne : wotsChain (plantCut H₀ a k cut) a i start (r.val - start) x ≠ k (i, r))
    (hhit : H₀ (a, i, r, wotsChain (plantCut H₀ a k cut) a i start (r.val - start) x) =
      k (i, ⟨r.val + 1, hr3⟩)) :
    Pr[ProbOracleComp.run
      (watchTarget (wotsTarget a k) (viaPlantCut a k cut (wotsChainM (w := w) a i start steps x))
        (fun _ => pure false)) fun q => pure (H₀ q)] = 1 := by
  induction steps with
  | zero => omega
  | succ s ih =>
    rw [wotsChainM, viaPlantCut_bind]
    by_cases hlast : r.val = start + s
    · have hlt : start + s < w := hlast ▸ r.isLt
      refine prob_watchTarget_bind_eq_one_of_run_pure H₀ (wotsTarget a k) _ _ _ _
        (by rw [run_viaPlantCut, run_wotsChainM]) ?_
      rw [dite_eq_left hlt, show (⟨start + s, hlt⟩ : Fin w) = r from Fin.ext hlast.symm,
        show s = r.val - start by omega]
      let xval := wotsChain (plantCut H₀ a k cut) a i start (r.val - start) x
      rw [show viaPlantCut a k cut (ProbOracleComp.query (a, i, r, xval)) =
          ProbOracleComp.query (a, i, r, xval) by
        unfold viaPlantCut
        change OracleComp.substitute _ (OracleComp.query (Sum.inr (a, i, r, xval))) = _
        rw [OracleComp.substitute_query]
        exact dite_eq_right fun ⟨_, _, _, he⟩ => hne he]
      rw [show ProbOracleComp.query (a, i, r, xval) =
            OracleComp.query (Sum.inr (a, i, r, xval)) >>= pure from rfl,
        prob_run_watchTarget_inr,
        show wotsTarget a k (a, i, r, xval) = some (k (i, ⟨r.val + 1, hr3⟩)) from
          dite_eq_left ⟨rfl, hr3⟩]
      exact ite_eq_left hhit
    · exact prob_watchTarget_bind_eq_one_of_left H₀ (wotsTarget a k) _ _ _ (ih (by omega))

/-- If coordinate `i` hits target `k (i, r + 1)` along the `plantCut` chain under `H0`, then
`watchTarget` over `wotsEvalVecM` accepts with probability `1`. -/
private theorem prob_watchTarget_wotsEvalVecM_eq_one {Salt X Msg : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) (cut : Fin L → ℕ)
    (enc : Msg → Fin L → Fin w) (m : Msg) (sig : Fin L → X) (i : Fin L) (r : Fin w)
    (hr1 : (enc m i).val ≤ r.val) (hr3 : r.val + 1 < w)
    (hne : wotsChain (plantCut H₀ a k cut) a i (enc m i).val (r.val - (enc m i).val) (sig i) ≠
      k (i, r))
    (hhit : H₀ (a, i, r, wotsChain (plantCut H₀ a k cut) a i (enc m i).val
      (r.val - (enc m i).val) (sig i)) = k (i, ⟨r.val + 1, hr3⟩)) :
    Pr[ProbOracleComp.run
      (watchTarget (wotsTarget a k)
        (viaPlantCut a k cut
          (wotsEvalVecM (w := w) a (fun j => (enc m j).val) (fun j => w - 1 - (enc m j).val) sig L))
        (fun _ => pure false)) fun q => pure (H₀ q)] = 1 := by
  have haux (n : ℕ) (hi : i.val < n) :
      Pr[ProbOracleComp.run
        (watchTarget (wotsTarget a k)
          (viaPlantCut a k cut
            (wotsEvalVecM (w := w) a (fun j => (enc m j).val) (fun j => w - 1 - (enc m j).val)
              sig n))
          (fun _ => pure false)) fun q => pure (H₀ q)] = 1 := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [wotsEvalVecM, viaPlantCut_bind]
      by_cases hnow : i.val = n
      · have hlt : n < L := hnow ▸ i.isLt
        refine prob_watchTarget_bind_eq_one_of_run_pure H₀ (wotsTarget a k) _ _ _ _
          (by rw [run_viaPlantCut, run_wotsEvalVecM]) ?_
        rw [dite_eq_left hlt, show (⟨n, hlt⟩ : Fin L) = i from Fin.ext hnow.symm,
          viaPlantCut_bind]
        exact prob_watchTarget_bind_eq_one_of_left H₀ (wotsTarget a k) _ _ _
          (prob_watchTarget_wotsChainM_eq_one H₀ a k cut i (enc m i).val
            (w - 1 - (enc m i).val) (sig i) r hr1 (by omega) hr3 hne hhit)
      · exact prob_watchTarget_bind_eq_one_of_left H₀ (wotsTarget a k) _ _ _ (ih (by omega))
  exact haux L i.isLt

/-- Combined target-watching hybrid program running round 1 against `H0`, round 2 against
`viaPlantCut`, and verification against `viaPlantCut` (total `<= 2 * T + L * (w - 1)` queries). -/
@[expose] public noncomputable def hybridWatchProg {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (a : Salt) (k : Fin L × Fin w → X)
    (pk : Fin L → X)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    ProbOracleComp (fun _ : WotsDom Salt X L w => X) Bool :=
  watchTarget (wotsTarget a k) (B ⟨a, pk, none⟩) fun resp =>
    match resp with
    | .forge m sig =>
      if requireSign then pure false
      else watchTarget (wotsTarget a k)
        (viaPlantCut a k (fun _ => w - 1)
          (wotsEvalVecM (w := w) a (fun j => (enc m j).val)
            (fun j => w - 1 - (enc m j).val) sig L)) (fun _ => pure false)
    | .sign m₀ st' =>
      let sig₀ : Fin L → X := fun i => k (i, enc m₀ i)
      let cut : Fin L → ℕ := fun i => (enc m₀ i).val
      watchTarget (wotsTarget a k)
        (viaPlantCut a k cut (B ⟨a, pk, some (st', sig₀)⟩)) fun resp₂ =>
          match resp₂ with
          | .sign _ _ => pure false
          | .forge m sig =>
            watchTarget (wotsTarget a k)
              (viaPlantCut a k cut
                (wotsEvalVecM (w := w) a (fun j => (enc m j).val)
                  (fun j => w - 1 - (enc m j).val) sig L)) (fun _ => pure false)

private theorem cylinderAcc_watchVerify_le {Salt X Msg : Type} {L w P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (a : Salt) (k : Fin L × Fin w → X)
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (hI : ∀ u ∈ O.fixed, ∀ y, wotsTarget a k u = some y → O.vals u ≠ y)
    (cut : Fin L → ℕ) (m : Msg) (sig : Fin L → X)
    (J : Finset (WotsDom Salt X L w)) (z : WotsDom Salt X L w → X)
    (hJI : Disjoint J O.fixed)
    (hJ : ∀ u ∈ J, ∀ y, wotsTarget a k u = some y → z u ≠ y) :
    cylinderAcc O.toPMF J z
      (watchTarget (wotsTarget a k)
        (viaPlantCut a k cut
          (wotsEvalVecM (w := w) a (fun j => (enc m j).val)
            (fun j => w - 1 - (enc m j).val) sig L)) (fun _ => pure false)) ≤
      ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) ^ (J.card + 1) := by
  have hq := isQueryBounded_viaPlantCut a k cut
    (isQueryBounded_wotsEvalVecM w a (fun j => (enc m j).val) (fun j => w - 1 - (enc m j).val)
      sig (fun _ => Nat.sub_le _ _) L)
  simpa using cylinderAcc_watchTarget_le (m := 0) O (wotsTarget a k) hI hq (fun _ => pure false)
    (fun _ _ _ _ _ => by simp [cylinderAcc_pure_false]) J z hJI hJ

/-- **Event B Bound.** Whenever `not badVal O a k`, `hybridWatchProg` accepts against `O.toPMF`
with probability at most `(2 * T + L * (w - 1)) / |X|`. -/
public theorem evalAgainstOracle_hybridWatchProg_le {Salt X Msg State : Type} {L w P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [Nonempty X] [DecidableEq X]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w) (a : Salt) (k : Fin L × Fin w → X)
    (pk : Fin L → X) (O : BitFixingOracle (WotsDom Salt X L w) X P) (hnb : ¬ badVal O a k)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    Pr[evalAgainstOracle O.toPMF (hybridWatchProg requireSign enc a k pk B)] ≤
      ((2 * T + L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have hI : ∀ u ∈ O.fixed, ∀ y, wotsTarget a k u = some y → O.vals u ≠ y := by
    intro ⟨a', i', r', x'⟩ hu y hy
    simp only [wotsTarget] at hy
    split_ifs at hy with h
    exact Option.some.inj hy ▸ not_badVal_ne hnb hu h.1 h.2
  have hmain := cylinderAcc_watchTarget_le (k := T) (m := T + L * (w - 1))
    O (wotsTarget a k) hI (hB ⟨a, pk, none⟩)
    (fun resp => match resp with
      | .forge m sig =>
        if requireSign then pure false
        else watchTarget (wotsTarget a k)
          (viaPlantCut a k (fun _ => w - 1)
            (wotsEvalVecM (w := w) a (fun j => (enc m j).val)
              (fun j => w - 1 - (enc m j).val) sig L)) (fun _ => pure false)
      | .sign m₀ st' =>
        watchTarget (wotsTarget a k)
          (viaPlantCut a k (fun i => (enc m₀ i).val)
            (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)) fun resp₂ =>
            match resp₂ with
            | .sign _ _ => pure false
            | .forge m sig =>
              watchTarget (wotsTarget a k)
                (viaPlantCut a k (fun i => (enc m₀ i).val)
                  (wotsEvalVecM (w := w) a (fun j => (enc m j).val)
                    (fun j => w - 1 - (enc m j).val) sig L)) (fun _ => pure false))
    (fun resp J z hJI hJ => by
      cases resp with
      | forge m sig =>
        cases requireSign
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (cylinderAcc_watchVerify_le enc a k O hI (fun _ => w - 1) m sig J z hJI hJ).trans
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ T) (by positivity))
        · simp only [↓reduceIte, cylinderAcc_pure_false]
          positivity
      | sign m₀ st' =>
        exact cylinderAcc_watchTarget_le (k := T) (m := L * (w - 1)) O (wotsTarget a k) hI
          (isQueryBounded_viaPlantCut a k _ (hB ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩))
          _ (fun resp₂ J' z' hJI' hJ' => by
            cases resp₂ with
            | sign _ _ =>
              simp only [cylinderAcc_pure_false]
              positivity
            | forge m sig => exact cylinderAcc_watchVerify_le enc a k O hI _ m sig J' z' hJI' hJ')
          J z hJI hJ)
    ∅ O.vals (Finset.disjoint_empty_left _) (by simp)
  simpa [hybridWatchProg, cylinderAcc_empty,
    show T + (T + L * (w - 1)) = 2 * T + L * (w - 1) by omega] using hmain

private theorem hybrid_ver_hit_eq_one {Salt X Msg : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (k : Fin L × Fin w → X) (pk : Fin L → X)
    (hpk : ∀ i : Fin L, ∀ hw : 0 < w, pk i = k (i, ⟨w - 1, by omega⟩))
    (cut : Fin L → ℕ) (m : Msg) (sig : Fin L → X)
    (hex_i : ∃ i : Fin L, (enc m i).val < cut i)
    (hwv : wotsVerify enc (plantAll H₀ a k) a pk m sig = true)
    (hnoA : hitBelowCut enc H₀ a k cut m sig = false) :
    Pr[ProbOracleComp.run
      (watchTarget (wotsTarget a k)
        (viaPlantCut a k cut
          (wotsEvalVecM (w := w) a (fun j => (enc m j).val)
            (fun j => w - 1 - (enc m j).val) sig L))
        (fun _ => pure false)) fun q => pure (H₀ q)] = 1 := by
  obtain ⟨i, hi⟩ := hex_i
  have hw0 : 0 < w := Nat.zero_lt_of_lt (enc m i).isLt
  have hver_i := (of_decide_eq_true hwv) i
  rw [hpk i hw0] at hver_i
  obtain ⟨r, hr1, hr3, hne, hhit⟩ := exists_preimg_hit_of_win H₀ a k cut enc m sig i hi
    hver_i hnoA
  exact prob_watchTarget_wotsEvalVecM_eq_one H₀ a k cut enc m sig i r hr1 hr3 hne hhit

/-- Pointwise dominance: winning the hybrid game without triggering `hitBelowCut` forces
`hybridWatchProg` to accept with probability at least as large. -/
public theorem hybrid_win_sub_hitA_le_watch {Salt X Msg State : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i)
    (hdom : requireSign = false → ∀ m : Msg, ∃ i : Fin L, (enc m i).val + 1 < w)
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) (pk : Fin L → X)
    (hpk : ∀ i : Fin L, ∀ hw : 0 < w, pk i = k (i, ⟨w - 1, by omega⟩))
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    let win (om₀ : Option Msg) (resp : WotsQuery Msg X State L) : Bool :=
      match resp with
      | .sign _ _ => false
      | .forge m sig =>
        match om₀ with
        | none => if requireSign then false else wotsVerify enc (plantAll H₀ a k) a pk m sig
        | some m₀ => decide (m ≠ m₀) && wotsVerify enc (plantAll H₀ a k) a pk m sig
    Pr[ProbOracleComp.run (B ⟨a, pk, none⟩) (fun q => pure (H₀ q)) >>= fun resp =>
      match resp with
      | .forge m sig => pure (win none (.forge m sig) &&
          !(if requireSign then false else hitBelowCut enc H₀ a k (fun _ => w - 1) m sig))
      | .sign m₀ st' =>
        ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
          (fun q => pure (plantCut H₀ a k (fun i => (enc m₀ i).val) q)) >>= fun resp₂ =>
          pure (win (some m₀) resp₂ && match resp₂ with
            | .sign _ _ => false
            | .forge m sig => !hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig)] ≤
      Pr[ProbOracleComp.run (hybridWatchProg requireSign enc a k pk B) fun q => pure (H₀ q)] := by
  intro win
  refine prob_watchTarget_ge H₀ (wotsTarget a k) (B ⟨a, pk, none⟩) _ _ fun resp => ?_
  cases resp with
  | forge m sig =>
    cases hreq : requireSign
    · simp only [win, hreq, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply]
      by_cases hboth : wotsVerify enc (plantAll H₀ a k) a pk m sig = true ∧
          hitBelowCut enc H₀ a k (fun _ => w - 1) m sig = false
      · rw [show (wotsVerify enc (plantAll H₀ a k) a pk m sig &&
            !hitBelowCut enc H₀ a k (fun _ => w - 1) m sig) = true by simp [hboth]]
        obtain ⟨i, hi⟩ := hdom hreq m
        simpa [ENNReal.toReal_one] using (hybrid_ver_hit_eq_one enc H₀ a k pk hpk (fun _ => w - 1)
          m sig ⟨i, by omega⟩ hboth.1 hboth.2).ge
      · have hf : (wotsVerify enc (plantAll H₀ a k) a pk m sig &&
            !hitBelowCut enc H₀ a k (fun _ => w - 1) m sig) = false := by
          cases h1 : wotsVerify enc (plantAll H₀ a k) a pk m sig with
          | false => rfl
          | true =>
            cases h2 : hitBelowCut enc H₀ a k (fun _ => w - 1) m sig with
            | true => rfl
            | false => exact absurd ⟨h1, h2⟩ hboth
        simp [hf]
    · simp [win, hreq]
  | sign m₀ st' =>
    dsimp only
    rw [← run_viaPlantCut H₀ a k (fun i => (enc m₀ i).val)
      (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)]
    refine prob_watchTarget_ge H₀ (wotsTarget a k) _ _ _ fun resp₂ => ?_
    cases resp₂ with
    | sign _ _ => simp [win]
    | forge m sig =>
      simp only [win, ProbComp.eval_pure, PMF.pure_apply]
      by_cases hall : m ≠ m₀ ∧ wotsVerify enc (plantAll H₀ a k) a pk m sig = true ∧
          hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig = false
      · obtain ⟨hne, hwv, hnoA⟩ := hall
        rw [show ((decide (m ≠ m₀) && wotsVerify enc (plantAll H₀ a k) a pk m sig) &&
            !hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig) = true by
          simp [hne, hwv, hnoA]]
        obtain ⟨i, hi⟩ := hinc m m₀ hne
        simpa [ENNReal.toReal_one] using (hybrid_ver_hit_eq_one enc H₀ a k pk hpk
          (fun j => (enc m₀ j).val) m sig ⟨i, hi⟩ hwv hnoA).ge
      · have hfalse : ¬ (true = ((decide (m ≠ m₀) &&
              wotsVerify enc (plantAll H₀ a k) a pk m sig) &&
              !hitBelowCut enc H₀ a k (fun i => (enc m₀ i).val) m sig)) := by
          intro heq
          have h := heq.symm
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
          obtain ⟨⟨hne, hwv⟩, hnoA⟩ := h
          exact hall ⟨hne, hwv, hnoA⟩
        rw [ite_eq_right hfalse, ENNReal.toReal_zero]
        exact ENNReal.toReal_nonneg

end Cslib.Crypto.AIROM.SaltedWOTS
