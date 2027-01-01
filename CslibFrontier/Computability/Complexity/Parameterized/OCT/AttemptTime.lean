/-
Copyright (c) 2027 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RegionJobs
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.SolverTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Tactic.PolyTime

/-!
# A clocked OCT compression attempt

The abstract compression may use different finite vertex types at every
prefix. The machine reads fixed names for these vertices. The two input
lists determine all port indices, region tags and certificate positions.

## Main results

* `Cslib.Complexity.OCT.Adaptive.exists_clocked_attempt` chooses one SAT
  checker and computes a complete compression attempt in polynomial time
  with unary fuel, including region generation and witness recovery.
-/

public section

namespace Cslib.Complexity.OCT.Adaptive

open Cslib.Logic Network Preprocess RankLoss Weights Solver SatSearch RegionSearch
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime SubexponentialSAT

private def readPositions {H : Type*} [DecidableEq H] (l : List H) (js : List ℕ) : Finset H :=
  l.toFinset.filter fun v => l.idxOf v ∈ js

private theorem scan_eq {W H U V : Type} [Fintype W] [Fintype H] [DecidableEq W]
    [DecidableEq H] [DecidableEq U] [DecidableEq V] {G : Instance W H} {F : Instance U V}
    [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]
    [DecidableRel F.inside] [DecidableRel F.cross] [DecidableRel F.outside]
    (hg : Enumerates G) (r : G.Renaming F) (check : PL.CNF ℕ × ℕ → Option Bool)
    (t : RestartInput) (h : Resources.base t.k t.inputLength
      (Isolation.budget t.c t.k) t.index ≤ t.fuel) :
    let rs := regions G hg (wrap (bypassCover shortlist) G hg) (t.k + 1)
      (Rates.block (t.k + 1) t.index)
    let tags := rs.map (positions G.h hg.hnodup hg.htotal)
    let lim : Fuel.Limited := fun u _ φ => check (φ.relabel Fin.val, u)
    (attempt G hg (bypassCover shortlist) lim t).map (Option.map (Iterative.Assignment.rows G)) =
      scanRows F check t.fuel t.k (Rates.padded Reduction.paddingFactor (t.k + 1) t.index)
        (readPositions F.h) tags := by
  intro rs tags lim
  have same (js : List ℕ) (v : H) :
      r.g v ∈ readPositions F.h js ↔ v ∈ readPositions G.h js := by
    simp [readPositions, r.hh, Cslib.ForMathlib.List.idxOf_map_of_injective r.g.injective]
  have read : tags.map (readPositions G.h) = rs := by
    have id (J : Finset H) :
        readPositions G.h (positions G.h hg.hnodup hg.htotal J) = J := by
      ext v
      simp only [readPositions, Finset.mem_filter, hg.htotal, Finset.mem_univ, mem_positions,
        true_and]
    simp [tags, List.map_map, Function.comp_def, id]
  rw [scanRows_map r _ _ _ _ _ _ same, attempt_eq]
  rw [ite_eq_left h]
  conv_rhs => rw [← Fuel.run_rows G
    (fun u => List.mem_toFinset.mp (hg.wtotal.symm ▸ Finset.mem_univ u))
    (fun v => List.mem_toFinset.mp (hg.htotal.symm ▸ Finset.mem_univ v)), read]

/-- A single SAT checker works uniformly over all indexed compression instances.
The machine finds the numbered port graph, generates its regions and evaluates
the padded queries. The two options distinguish timeout, a negative answer
and a successful certificate, even when every certificate row is empty.

The two lists, initial colors and three edge predicates are polynomial-time
computations on a fixed encoding. Only the correspondence on the two
enumerated lists is required. The schedule is the one used by the adaptive
restart, so the padded arity fits a polynomial in the unary budget. -/
theorem exists_clocked_attempt :
    ∃ (check : PL.CNF ℕ × ℕ → Option Bool) (dec : SatSearch.SAT) (e : ℕ) (B : ℝ),
      SatSearch.Spec dec ∧ 0 ≤ B ∧
      (∀ n (φ : Formula n), Counter.Width3 φ →
        ∃ u ≤ (n + φ.length + 2) ^ e * ⌈Real.exp (B * interpolationScale n)⌉₊,
          ∀ t, check (φ.relabel Fin.val, t) = if u ≤ t then some (dec n φ) else none) ∧
      ∀ {α U V : Type} [DecidableEq U] [DecidableEq V]
        {enc : α ↪ List Bool} {eu : U ↪ List Bool} {ev : V ↪ List Bool}
        {W H : α → Type} [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
        [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
        {G : ∀ x, Instance (W x) (H x)} {F : α → Instance U V}
        [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).cross]
        [∀ x, DecidableRel (G x).outside] [∀ x, DecidableRel (F x).inside]
        [∀ x, DecidableRel (F x).cross] [∀ x, DecidableRel (F x).outside]
        (hg : ∀ x, Enumerates (G x)) (_ : ∀ x, (G x).Renaming (F x))
        {k I i t : α → ℕ},
      (∀ x, Fintype.card (W x) ≤ k x + 1) → (∀ x, i x ≤ Nat.log 2 (k x + 1)) →
      ComputableInPolyTime (fun x => RestartInput.mk (k x) (I x) gridFactor (i x) (t x))
        enc encRestartInput →
      ComputableInPolyTime (fun x => (F x).w) enc (encList eu) →
      ComputableInPolyTime (fun x => (F x).h) enc (encList ev) →
      ComputableInPolyTime (fun p : α × V => (F p.1).base p.2) (encProd enc ev) encBool →
      ComputableInPolyTime (fun p : α × U × U => decide ((F p.1).inside p.2.1 p.2.2))
        (encProbe enc eu eu) encBool →
      ComputableInPolyTime (fun p : α × U × V => decide ((F p.1).cross p.2.1 p.2.2))
        (encProbe enc eu ev) encBool →
      ComputableInPolyTime (fun p : α × V × V => decide ((F p.1).outside p.2.1 p.2.2))
        (encProbe enc ev ev) encBool →
      let lim : Fuel.Limited := fun u _ φ => check (φ.relabel Fin.val, u)
      ComputableInPolyTime (fun x =>
        (attempt (G x) (hg x) (bypassCover shortlist) lim
          ⟨k x, I x, gridFactor, i x, t x⟩).map (Option.map (Iterative.Assignment.rows (G x))))
        enc (encSilentOption (encSilentOption encAssignmentRows)) := by
  obtain ⟨check, dec, e, B, hscan, spec, pos, bound⟩ := exists_clocked_scan
  refine ⟨check, dec, e, B, spec, pos, bound, ?_⟩
  intro α U V _ _ enc eu ev W H _ _ _ _ G F _ _ _ _ _ _ hg r k I i t hsize hi ht hw hh hb
    hin hc ho lim
  let req x := RestartInput.mk (k x) (I x) gridFactor (i x) (t x)
  have hf := encRestartInput_fuel_polyTime ht
  have hq : ComputableInPolyTime (fun x => MinorInput.mk (t x) (Fintype.card (W x))
      (G x).h.length (portInput (G x))) enc encMinorInput := by
    have port := computableInPolyTime_portInput hw hh hb hc ho
    apply (encMinorInput_mk_polyTime hf (length_list' hw) (length_list' hh) port).of_enc_eq
    intro x
    have len : (G x).w.length = Fintype.card (W x) := by
      rw [← List.toFinset_card_of_nodup (hg x).wnodup, (hg x).wtotal, Finset.card_univ]
    rw [portInput_map (G x) (F x) _ _ (r x).hw (r x).hh (r x).hc (r x).ho (r x).hb,
      (r x).hw, (r x).hh, List.length_map, List.length_map, len]
  have hk := encRestartInput_k_polyTime ht
  have hn : ComputableInPolyTime (fun x => Rates.padded Reduction.paddingFactor (k x + 1) (i x))
      enc encUnary := by
    have hp : ComputableInPolyTime (fun x => 2 ^ i x) enc encUnary := by
      apply (binary_min_unary' (unary_succ.comp' hk)
        (binary_two_pow.comp' (encRestartInput_index_polyTime ht))).of_enc_eq
      exact fun x => congrArg encUnary (min_eq_right (Nat.pow_le_of_le_log (Nat.succ_ne_zero _)
        (hi x))).symm
    polytime [Rates.padded]
  let P x := Resources.base (k x) (I x) (Isolation.budget gridFactor (k x)) (i x) ≤ t x
  let X := {x // P x}
  let sub : X ↪ List Bool := (Function.Embedding.subtype P).trans enc
  have proj : ComputableInPolyTime (fun x : X => x.val) sub enc := of_eq fun _ => rfl
  have htags := computableInPolyTime_regions (W := fun x : X => W x) (H := fun x => H x)
    (fun x => G x) (fun x => hg x) (ht.comp' proj) (hq.comp' proj)
    (fun x => hsize x) (fun x => x.property)
  let eb := encList encUnary
  have hm : ComputableInPolyTime (fun p : X × List ℕ × V =>
      decide (p.2.2 ∈ readPositions (F p.1).h p.2.1)) (encProbe sub eb ev) encBool := by
    simp only [readPositions, Finset.mem_filter, List.mem_toFinset]
    have hh' := hh.comp' proj
    polytime [encProbe]
  have pair {β : Type} (code : β ↪ List Bool) :
      ComputableInPolyTime (fun p : X × β => (p.1.val, p.2)) (encProd sub code)
        (encProd enc code) := (proj.comp' (fst _ _)).prod (snd _ _)
  have run := computableInPolyTime_scanRows (A := fun x : X => F x)
    (region := fun x => readPositions (F x).h)
    (hb.comp' (pair ev)) (hf.comp' proj) (hw.comp' proj) (hh.comp' proj)
    (hin.comp' (pair _)) (hc.comp' (pair _)) (ho.comp' (pair _))
    (unary_to_binary.comp' (hk.comp' proj)) (hn.comp' proj) htags hm (hscan eb)
  obtain ⟨words, hwords, agree⟩ := run.exists_bits_extension
  have raw : ComputableInPolyTime enc enc encBits := of_eq fun _ => rfl
  refine ((computableInPolyTime_restartTest.comp' ht).ite'
    (hwords.comp' raw) (const [])).of_enc_eq fun x => ?_
  by_cases h : P x
  · rw [scan_eq (hg x) (r x) check (req x) h]
    simp only [req, P] at h ⊢
    rw [ite_eq_left (decide_eq_true h)]
    exact (agree ⟨x, h⟩).symm
  · rw [attempt_eq]
    dsimp only [P] at h ⊢
    simp only [h, ite_false, Option.map_none, decide_false, Bool.false_eq_true]
    rfl

end Cslib.Complexity.OCT.Adaptive
