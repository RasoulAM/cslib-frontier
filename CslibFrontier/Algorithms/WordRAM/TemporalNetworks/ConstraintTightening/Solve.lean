/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ConstraintTightening.Search
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.WramOmega

/-!
# Correctness and cost of the constraint-tightening program

On a network in memory, `tightenProg` writes the entries of
`IncrementalPathConsistency.tightenLocal` for some order of the vertices, and the vertices visited
in full pay for its memory operations
(`tightenProg_triple`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.ConstraintTightening
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open TemporalNetworks.IncrementalPathConsistency (localRun tightenLocal)
open Cslib.WordRAM.Signed (encodeDist)
open EntryRemoval (HT rd wr cl Bd bd_zero Room cle cadd_eq cle_eq)
open Cslib.ForMathlib.Nat (pairSwap pairSwap_lt_two_mul)
open Cslib.ForMathlib.Nat renaming pairSwapFin → back, pairSwapFin_pairSwapFin → back_back,
  pairSwapFin_ne → back_ne

variable {n m w M : ℕ} {g : Arrays n m} {s : Memory.State}

/-- The state before anything was written. -/
def St.blank (g : Arrays n m) (D : Fin n → Fin n → WithTop ℤ) : St n m where
  weight j := D (g.tail j) (g.head j)
  mark _ := false
  cnt _ := 0
  toA _ := ⊤
  fromB _ := ⊤
  lst _ := []
  stk _ := []

private theorem startP_triple {D : Fin n → Fin n → WithTop ℤ} (h : Holds w g (St.blank g D) s)
    (hw : Room w M) {c : WithTop ℤ} (a b : Fin n)
    (h₁ : VisitOk M g c a 1 (St.init g D a b))
    (h₂ : VisitOk M g c b 0 (St.visit g c a 1 (St.init g D a b, 0)).1) :
    HT w s (startP (⟨n, m⟩, encodeDist c, a, b)) (2 + startCost g c a b (St.init g D a b))
      fun r t => r = (St.start g c a b (St.init g D a b)).2 ∧
        Holds w g (St.start g c a b (St.init g D a b)).1 t := by
  have ha := a.isLt
  have hb := b.isLt
  have h1 : Fits w 1 := hw.fits.of_le (by omega)
  have h0 : swapTop (encodeDist 0) = 1 := rfl
  have k₁ := h.setToA a (v := 0) (h0 ▸ h1)
  have k₂ := k₁.setFromB b (v := 0) (h0 ▸ h1)
  rw [h0] at k₁ k₂
  have e : ({ St.blank g D with
      toA := Function.update (St.blank g D).toA a 0
      fromB := Function.update (St.blank g D).fromB b 0 } : St n m) = St.init g D a b := by
    simp only [St.blank, St.init, St.mk.injEq, true_and, and_true]
    constructor <;> funext v <;> simp [Function.update_apply]
  unfold startP startCost
  refine wr h.lt h1 <| wr h.lt h1 ?_
  dsimp only at k₂ ⊢
  rw [e] at k₂
  refine cl (visit_triple k₂ hw a 1 0 h₁) fun _ t ⟨hr, ht⟩ => ?_
  subst hr
  exact (visit_triple ht hw b 0 _ h₂).mono (by omega) fun _ _ h => h

variable {Γ : SimpleGraph (Fin n)} [DecidableRel Γ.Adj] {D : Fin n → Fin n → WithTop ℤ}

private theorem searchP_triple (h : Holds w g (St.blank g D) s) (hg : g.Rep Γ)
    (hw : Room w ((2 * n + 1) * M)) {c : ℤ} (hc : Bd M (c : WithTop ℤ)) (hD : ∀ i j, Bd M (D i j))
    {a b : Fin n} (hab : a ≠ b) :
    SearchSafe w (⟨n, m⟩, encodeDist (c : WithTop ℤ), a, b) s ∧
    ∃ vs : List (Fin n), (∀ v, v ∈ vs) ∧
      HT w s (searchP (⟨n, m⟩, encodeDist (c : WithTop ℤ), a, b))
        (14 + 45 * g.degSum (localRun Γ vs D a b c).2) fun _ t => ∃ σ, Holds w g σ t ∧
          ∀ j, σ.weight j = (localRun Γ vs D a b c).1.weight (g.tail j) (g.head j) := by
  obtain ⟨h₁, h₂, hI, hle, vs, hvs, hwt, hcost⟩ :=
    search_spec hg hc hD hab (N := rounds ⟨n, m⟩) (by unfold rounds; dsimp only; omega)
  have hs := startP_triple h hw a b h₁ h₂
  obtain ⟨-, -, -, hr, ht⟩ := framedTriple_iff_realization.mp hs
  obtain ⟨hsafe, hrun⟩ := run_triple hw
    (fun q => ∃ p, Rel g Γ D M (fun _ => True) q.1 q.2 p)
    (fun q ⟨p, hp⟩ hlt => ⟨hp.roundOk hg hc,
      let ⟨p', hp', _⟩ := hp.round hg hc hD hlt; ⟨p', hp'⟩⟩) _ _ _ hI ht hle
  refine ⟨⟨hw.fits.of_le (by omega), hr ▸ hsafe⟩, vs, hvs, ?_⟩
  unfold searchP
  refine Memory.FramedTriple.mono (Memory.FramedTriple.seq hs subset_rfl ?_)
    (show _ + (rounds ⟨n, m⟩ * 0 + runCost g c (rounds ⟨n, m⟩)
      (St.start g c a b (St.init g D a b))) ≤ _ by omega) fun _ _ h => h
  rw [hr]
  exact cl hrun (fun _ t ht => .pure ⟨_, ht, hwt⟩) (by omega)

/-- The output words. -/
def outWords (g : Arrays n m) : Option (Fin n → Fin n → WithTop ℤ) → List ℕ
  | none => [0]
  | some D => 1 :: (List.finRange (2 * m)).map fun j => encodeDist (D (g.tail j) (g.head j))

/-- What the program needs before it starts: the network and the new constraint are in memory, and
the memory behind them is empty. -/
structure Input (w : ℕ) (g : Arrays n m) (D : Fin n → Fin n → WithTop ℤ) (c : ℤ)
    (j : Fin (2 * m)) (s : Memory.State) : Prop where
  holds : Holds w g (St.blank g D) ⟨s.mem, s.frontier + Lay.size ⟨n, m⟩⟩
  bound : s.mem (Lay.bound ⟨n, m⟩) = encodeDist (c : WithTop ℤ)
  arc : s.mem (Lay.arc ⟨n, m⟩) = j

-- Both branches write a length and a status; only success includes the existing weight block.
private theorem writeOutput_triple {σ : St n m} {t : Memory.State} (ht : Holds w g σ t)
    {result : Option (Fin n → Fin n → WithTop ℤ)}
    (hσ : match result with
      | none => True
      | some D' => ∀ j, σ.weight j = D' (g.tail j) (g.head j))
    {k : ℕ} (hk : 2 ≤ k) :
    HT w t (Memory.write (Lay.bound ⟨n, m⟩) (if result.isSome then 2 * m + 1 else 1) >>= fun _ =>
      Memory.write (Lay.arc ⟨n, m⟩) result.isSome.toNat >>= fun _ => pure (Lay.bound ⟨n, m⟩))
      k fun r t => outputList t.mem r = outWords g result ∧
        Fits w (r + (outWords g result).length) ∧ t.frontier = Lay.scratch ⟨n, m⟩ + 1 := by
  have hlen : (outWords g result).length = if result.isSome then 2 * m + 1 else 1 := by
    cases result <;> simp [outWords]
  have hsize : (outWords g result).length ≤ 2 * m + 1 := by
    cases result <;> simp [outWords]
  refine wr ht.lt (hlen ▸ ht.fits_le (by wram_omega)) <|
    wr ht.lt (ht.fits_le ((Bool.toNat_le _).trans (by wram_omega))) <|
      .pure ⟨outputList_eq_iff.mpr ⟨?_, ?_⟩, ht.fits_le (by wram_omega), ht.fr⟩
  · dsimp only
    rw [Function.update_of_ne (by wram_omega), Function.update_self, hlen]
  · cases result with
    | none => exact Block.holdsList_cons_iff.mpr ⟨Function.update_self .., Block.holdsList_nil _ _⟩
    | some D' =>
      refine Block.holdsList_cons_iff.mpr ⟨Function.update_self .., fun i => ?_⟩
      change (Function.update (Function.update t.mem _ _) _ _ : ℕ → ℕ) _ =
        ((List.finRange (2 * m)).map _)[i.val]
      simp only [List.getElem_map, List.getElem_finRange]
      rw [Function.update_of_ne (by wram_omega), Function.update_of_ne (by wram_omega),
        show Lay.bound ⟨n, m⟩ + 1 + 1 + i.val = Lay.wt ⟨n, m⟩ + i.val by wram_omega]
      let j : Fin (2 * m) := ⟨i.val, by simpa using i.isLt⟩
      exact (ht.weight j).trans (congrArg encodeDist (hσ j))

/-- **Correctness and cost of the program.** -/
theorem tightenProg_triple {c : ℤ} {j : Fin (2 * m)} (h : Input w g D c j s) (hg : g.Rep Γ)
    (hw : Room w ((2 * n + 1) * M)) (hf : Fits w (s.frontier + Lay.size ⟨n, m⟩))
    (hc : Bd M (c : WithTop ℤ)) (hD : ∀ i j, Bd M (D i j)) :
    TightenSafe w (n, m) s ∧ ∃ vs : List (Fin n), (∀ v, v ∈ vs) ∧
      HT w s (tightenProg (n, m)) (24 + 45 *
          if tightenLocal Γ vs D (g.tail j) (g.head j) c = none then 0
          else g.degSum (localRun Γ vs D (g.tail j) (g.head j) c).2) fun r t =>
        outputList t.mem r = outWords g (tightenLocal Γ vs D (g.tail j) (g.head j) c) ∧
          Fits w (r + (outWords g (tightenLocal Γ vs D (g.tail j) (g.head j) c)).length) ∧
            t.frontier = Lay.scratch ⟨n, m⟩ + 1 := by
  obtain ⟨hh, hb, ha⟩ := h
  have hj := j.isLt
  have hbj := pairSwap_lt_two_mul j.isLt
  have hMle : M ≤ (2 * n + 1) * M := Nat.le_mul_of_pos_left _ (by omega)
  have hsum : Fits w (encodeDist (c : WithTop ℤ) + encodeDist (D (g.head j) (g.tail j)) + 1) :=
    hw.add (hc.mono hMle) ((hD _ _).mono hMle)
  have hwb := hh.weight (back j)
  simp only [St.blank, Arrays.tail_back, Arrays.head_back] at hwb
  have hwb' : s.mem (Lay.wt ⟨n, m⟩ + pairSwap j) = encodeDist (D (g.head j) (g.tail j)) := hwb
  have h₁ := hh.setScratch hsum
  have hchk : checked ⟨n, m⟩ s = ⟨Function.update s.mem (Lay.scratch ⟨n, m⟩)
      (encodeDist (c : WithTop ℤ) + encodeDist (D (g.head j) (g.tail j)) + 1),
        s.frontier + Lay.size ⟨n, m⟩⟩ := by
    rw [checked, hb, ha, hwb']
  have hta := h₁.tail j
  have htb := h₁.tail (back j)
  have hwj : _ = encodeDist (D (g.tail j) (g.head j)) := h₁.weight j
  obtain ⟨hsafe, vs, hvs, hsearch⟩ := searchP_triple (Γ := Γ) h₁ hg hw hc hD (hg.arc j).ne
  refine ⟨⟨hw.fits.of_le (by omega), hf, fun _ _ => ?_⟩, vs, hvs, ?_⟩
  · dsimp only
    rw [hchk, hb, ha]
    dsimp only at hta htb ⊢
    rw [hta]
    have htb' : Function.update s.mem (Lay.scratch ⟨n, m⟩)
      (encodeDist (c : WithTop ℤ) + encodeDist (D (g.head j) (g.tail j)) + 1)
        (Lay.tail ⟨n, m⟩ + pairSwap j) = g.head j := htb
    rw [htb']
    exact hsafe
  unfold tightenProg
  refine Memory.FramedTriple.mono (c := 23 + 45 * (if tightenLocal Γ vs D (g.tail j) (g.head j) c =
    none then 0 else g.degSum (localRun Γ vs D (g.tail j) (g.head j) c).2) + 1)
    (Memory.FramedTriple.allocDirty_bind hf ?_) (by omega) fun _ _ h => h
  refine rd hh.lt hb <|
    rd hh.lt ha ?_
  simp only [revP, pure_bind]
  refine rd hh.lt hwb' ?_
  simp only [EntryRemoval.addP_eq, bind_assoc, pure_bind, EntryRemoval.leP, cadd_eq]
  refine wr hh.lt hsum ?_
  have hz : (0 : ℕ) = encodeDist (0 : WithTop ℤ) := rfl
  have hle (u v : WithTop ℤ) : cle (encodeDist u) (encodeDist v) = 1 ↔ u ≤ v := by
    rw [cle_eq]
  have hcle : cle 0 (encodeDist ((c : WithTop ℤ) + D (g.head j) (g.tail j))) = 1 ↔
      0 ≤ (c : WithTop ℤ) + D (g.head j) (g.tail j) := hz ▸ hle 0 _
  by_cases hcon : 0 ≤ (c : WithTop ℤ) + D (g.head j) (g.tail j)
  · rw [ite_eq_left (hcle.mpr hcon)]
    refine rd hh.lt hwj <|
      rd hh.lt hta <|
      rd hh.lt htb ?_
    by_cases hlt : D (g.tail j) (g.head j) < c
    · have e : tightenLocal Γ vs D (g.tail j) (g.head j) c = some D := by
        rw [tightenLocal, ite_eq_right hcon.not_gt, ite_eq_left hlt]
      rw [e, ite_eq_right ((hle _ _).not.mpr hlt.not_ge)]
      exact writeOutput_triple (result := some D) h₁ (fun _ => rfl) (by omega)
    · have e : tightenLocal Γ vs D (g.tail j) (g.head j) c =
          some (localRun Γ vs D (g.tail j) (g.head j) c).1.weight := by
        rw [tightenLocal, ite_eq_right hcon.not_gt, ite_eq_right hlt]
      rw [e, ite_eq_left ((hle _ _).mpr (not_lt.mp hlt)), ite_eq_right (by simp)]
      exact cl hsearch fun _ t ⟨σ, ht, hσ⟩ =>
        writeOutput_triple (result := some _) ht hσ (by omega)
  · have e : tightenLocal Γ vs D (g.tail j) (g.head j) c = none :=
      ite_eq_left (not_le.mp hcon)
    rw [ite_eq_right (hcle.not.mpr hcon), e]
    exact writeOutput_triple (result := none) h₁ trivial (by omega)

-- The edge is between vertices 0 and 1, with vertex 2 isolated.
-- The existing zero bound is stricter than the proposed +1. The reverse entry is infinite.
private example :
    let s := Memory.State.init [3, 1, 0, 1, 2, 2, 0, 1, 0, 1, 2, 0, 0, 1]
    let spec := Memory.spec 6
    let p := tightenProg (3, 1)
    let t := spec.clientState s p
    spec.clientResult s p = 11 ∧ (t.mem 11, t.mem 12, t.mem 13, t.mem 14) = (3, 1, 0, 1) := by
  decide

-- A proposed −1 bound and zero reverse entry fail the reverse check.
-- Both entries survive even though the output list contains only the failure status.
private example :
    let s := Memory.State.init [3, 1, 0, 1, 2, 2, 0, 1, 0, 1, 3, 0, 1, 0]
    let spec := Memory.spec 6
    let p := tightenProg (3, 1)
    let t := spec.clientState s p
    spec.clientResult s p = 11 ∧ (t.mem 11, t.mem 12, t.mem 13, t.mem 14) = (1, 0, 1, 0) := by
  decide

end Cslib.Algorithms.WordRAM.ConstraintTightening
