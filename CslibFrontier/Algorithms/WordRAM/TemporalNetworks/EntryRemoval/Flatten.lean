/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Rows
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Flattening in the entry-removal program

The first phase of the program finds the first time-points of the groups with `STNU.roots` and
replaces the network by `ExtendedSTNU.flatten` (`flattenProg_triple`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.WordRAM.Signed (encodeDist)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}

/-! ### The first time-points of the groups -/

private theorem initRoot_loop (h : Holds w ws σ s) (hw : Fits w n) :
    HT w s (forRangeProg initRoot ⟨n, m, ws⟩ n) (1 * n) fun _ t =>
      Holds w ws { σ with root := id } t := by
  refine loop (fun k t => Holds w ws { σ with
    root := fun z => if z.val < k then id z else σ.root z } t) (by simpa using h)
    (fun z t ht => ?_) fun t ht => ht.cast (by simp only [Fin.is_lt, ite_true])
  unfold initRoot
  refine (ht.wr_root z (v := z) (hw.of_le z.isLt.le)).mono le_rfl fun _ _ h₁ => h₁.cast ?_
  exact congrArg (fun f => { σ with root := f }) (update_lt id σ.root z)

/-- The state with other first time-points. -/
private abbrev withRoots (σ : St n m) (p : (Fin n → Fin n) × (Fin n → ℤ)) : St n m :=
  { σ with root := p.1, off := p.2 }

private theorem rootLink_triple {p : (Fin n → Fin n) × (Fin n → ℤ)}
    (h : Holds w ws (withRoots σ p) s) (k : Fin m)
    (hf : Fits w (encodeDist (σ.net.lower k) + encodeDist (p.2 (σ.net.act k)) + 1)) :
    HT w s (rootLink (⟨n, m, ws⟩, k)) 9 fun _ t =>
      Holds w ws (withRoots σ (σ.net.rootStep p k)) t := by
  unfold rootLink STNU.rootStep
  refine rd (h.lt_low k) (h.low k) <| rd (h.lt_upp k) (h.upp k) <| rd (h.lt_act k) (h.act k) <|
    rd (h.lt_tgt k) (h.tgt k) <| rd (h.lt_root _) (h.root _) <| rd (h.lt_off _) (h.off _) ?_
  refine cl (h.addT hf) fun _ _ ⟨e, h₁⟩ => ?_
  subst e
  have he : encodeDist (σ.net.lower k) = encodeDist (σ.net.upper k) ↔
      σ.net.lower k = σ.net.upper k := by
    rw [Signed.encodeDist_injective.eq_iff, WithTop.coe_inj]
  simp only [he]
  split_ifs with hk
  · refine cl (h₁.wr_root _ (h.root (σ.net.act k) ▸ h.fit _)) fun _ _ h₂ => ?_
    have hv : Fits w (encodeDist ((σ.net.lower k + p.2 (σ.net.act k) : ℤ) : WithTop ℤ)) :=
      WithTop.coe_add (σ.net.lower k) (p.2 (σ.net.act k)) ▸ fit_add hf
    have h₃ := h₂.wr_off (σ.net.tgt k) hv
    exact h₃.mono (by omega) fun _ _ h => h
  · exact .pure h₁

section Bounds
variable {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {ρ : Fin n → ℕ}

private theorem upTo_bd (hN : N.WellFormed) (hbd : NetBd N M)
    (hρ : ∀ k, ρ (N.act k) < ρ (N.tgt k)) {x y : Fin n} {a : ℤ} (h : N.UpTo x y a) :
    0 ≤ a ∧ a ≤ ρ x * M := by
  induction h with
  | refl => exact ⟨le_rfl, by positivity⟩
  | @step k y a hk _ ih =>
    have h₁ := (bd_coe.mp (hbd.lower k)).2
    have h₂ := hN.lower_pos k
    have h₃ : (ρ (N.act k) : ℤ) + 1 ≤ ρ (N.tgt k) := by exact_mod_cast hρ k
    constructor
    · linarith [ih.1]
    · nlinarith [ih.2, mul_le_mul_of_nonneg_right h₃ (Int.natCast_nonneg M)]

/-- The times since the first time-points are at most the sum of `n - 1` durations. -/
private theorem off_bd (hN : N.WellFormed) (hbd : NetBd N M)
    (hρ : ∀ k, ρ (N.act k) < ρ (N.tgt k)) (hn : ∀ x, ρ x < n) {x y : Fin n} {a : ℤ}
    (h : N.UpTo x y a) : 0 ≤ a ∧ a + M ≤ (n * M : ℕ) := by
  obtain ⟨h₁, h₂⟩ := upTo_bd hN hbd hρ h
  have h₃ : (ρ x : ℤ) + 1 ≤ n := by exact_mod_cast hn x
  push_cast
  exact ⟨h₁, by nlinarith [mul_le_mul_of_nonneg_right h₃ (Int.natCast_nonneg M)]⟩

private theorem le_mul_of_fin (x : Fin n) : M ≤ n * M := Nat.le_mul_of_pos_left M x.pos

end Bounds

private theorem rootRounds_loop {ρ : Fin n → ℕ} (h : Holds w ws σ s) (hw : Room w (n * M))
    (hbd : NetBd σ.net M) (hN : σ.net.WellFormed) (hρ : ∀ k, ρ (σ.net.act k) < ρ (σ.net.tgt k))
    (hn : ∀ x, ρ x < n) (hr : σ.root = id) (ho : σ.off = 0) :
    HT w s (forRangeProg rootRound ⟨n, m, ws⟩ n) ((9 * m + 1) * n) fun _ t =>
      Holds w ws (withRoots σ (σ.net.roots (List.finRange m) n)) t := by
  refine loop (fun r t => Holds w ws (withRoots σ (σ.net.roots (List.finRange m) r)) t)
    (h.cast (by cases σ; simp_all [STNU.roots])) (fun r t ht => ?_) fun _ ht => ht
  unfold rootRound
  refine rd ht.pos rfl ?_
  have hup := STNU.roots_up (N := σ.net.toSTNU) (List.finRange m) r
  rw [show σ.net.roots (List.finRange m) (r + 1) = (List.finRange m).foldl σ.net.rootStep
    (σ.net.roots (List.finRange m) r) from Function.iterate_succ_apply' _ _ _]
  generalize σ.net.roots (List.finRange m) r = p at *
  refine (loop (c := 9) (N := m) (fun k t => Holds w ws
    (withRoots σ (((List.finRange m).take k).foldl σ.net.rootStep p)) t)
    (by simpa using ht) (fun k t ht => ?_)
    fun t ht => by rwa [List.take_of_length_le (by simp)] at ht).mono
      (show 9 * m ≤ _ by omega) fun _ _ h => h
  rw [List.take_succ_finRange (Fin.isLt _), List.foldl_concat]
  have hb := off_bd hN hbd hρ hn
    (STNU.foldl_rootStep_up hup ((List.finRange m).take k) (σ.net.act k))
  refine rootLink_triple ht k (hw.add ((hbd.lower k).mono (le_mul_of_fin (σ.net.act k))) ?_)
  rw [bd_coe]
  omega

/-! ### The flattened network -/

/-- A program that computes a matrix, one entry after the other. The old value of the entry may be
used. -/
private theorem fill_loop {p c : ℕ} {row : Lay × ℕ → Memory.Prog Unit}
    {cell : (Lay × ℕ) × ℕ → Memory.Prog Unit} {τ : (Fin n → Fin p → WithTop ℤ) → St n m}
    {A F : Fin n → Fin p → WithTop ℤ}
    (hrow : ∀ i, row (⟨n, m, ws⟩, i) =
      Memory.read 0 >>= fun _ => forRangeProg cell (⟨n, m, ws⟩, i) p)
    (hcell : ∀ {B s}, Holds w ws (τ B) s → ∀ (i : Fin n) (j : Fin p), B i j = A i j →
      HT w s (cell ((⟨n, m, ws⟩, i), j)) c fun _ t => Holds w ws (τ (set2 B i j (F i j))) t)
    (h : Holds w ws (τ A) s) :
    HT w s (forRangeProg row ⟨n, m, ws⟩ n) ((c * p + 1) * n) fun _ t => Holds w ws (τ F) t := by
  refine loop (fun i t => Holds w ws (τ fun a b => if a.val < i then F a b else A a b) t)
    (by simpa using h) (fun i t ht => ?_) fun t ht => by simpa using ht
  rw [hrow]
  refine rd ht.pos rfl ?_
  refine (loop (c := c) (fun j t => Holds w ws (τ fun a b => if a = i ∧ b.val < j then F i b else
    if a.val < i.val then F a b else A a b) t) (by simpa using ht) (fun j t ht => ?_)
    fun t ht => ht.cast ?_).mono (by omega) fun _ _ h => h
  · exact (hcell ht i j (by simp)).mono le_rfl fun _ _ h₁ => h₁.cast (by
      rw [set2_row (fun a b => if a.val < i.val then F a b else A a b) (F i)])
  · congr 1; funext a c
    by_cases ha : a = i
    · subst ha; simp
    · have : a.val ≠ i.val := fun h => ha (Fin.ext h)
      simp only [ha, false_and, ite_false]; congr 1; exact propext (by omega)

/-- What is known about the times since the first time-points. -/
private abbrev OffBd (M : ℕ) (o : Fin n → ℤ) : Prop := ∀ x, 0 ≤ o x ∧ o x + M ≤ (n * M : ℕ)

private theorem OffBd.bd {o : Fin n → ℤ} (h : OffBd M o) (x : Fin n) : Bd (n * M) (o x) := by
  have := h x
  rw [bd_coe]
  omega

private theorem NetBd.flatten {N : ExtendedSTNU (Fin n) (Fin m) ℤ} (h : NetBd N M)
    {r : Fin n → Fin n} {o : Fin n → ℤ} (ho : OffBd M o) : NetBd (N.flatten r o) (n * M) where
  req x z := by
    have hM {v} (h : Bd M v) : Bd (n * M) v := h.mono (le_mul_of_fin x)
    unfold ExtendedSTNU.flatten
    dsimp only
    by_cases hxz : r x = r z
    · rw [ite_eq_left hxz]; exact bd_top
    rw [ite_eq_right hxz]
    refine Bd.inf ?_ (bd_finset_inf _ fun y _ => ?_)
    · split_ifs; exacts [hM (h.req x z), bd_top]
    · split_ifs with hy
      · intro c hc
        cases hq : N.req y z with
        | top => simp [hq] at hc
        | coe q =>
          have h₁ := ho y
          have h₂ := bd_coe.mp (hq ▸ h.req y z)
          have h₃ : 0 ≤ q := by exact_mod_cast hq ▸ hy.2
          have h₄ : o y + q = c := by exact_mod_cast hq ▸ hc
          omega
      · exact bd_top
  wait x k := by
    unfold ExtendedSTNU.flatten
    dsimp only
    split_ifs; exacts [bd_top, (h.wait x k).mono (le_mul_of_fin x)]
  lower k := (h.lower k).mono (le_mul_of_fin (N.act k))
  upper k := (h.upper k).mono (le_mul_of_fin (N.act k))

/-- What is left of a requirement at its place. -/
private def negPlace (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (r : Fin n → Fin n) (i j : Fin n) :
    WithTop ℤ :=
  if r i = r j then ⊤ else if N.req i j < 0 then N.req i j else ⊤

/-- What the requirement from `y` to `j` contributes to the entry from `i` to `j`. -/
private def moved (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (r : Fin n → Fin n) (o : Fin n → ℤ)
    (i j y : Fin n) : WithTop ℤ :=
  if r y = i then if r i = r j then ⊤ else if 0 ≤ N.req y j then o y + N.req y j else ⊤ else ⊤

private theorem flatten_req (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (r : Fin n → Fin n)
    (o : Fin n → ℤ) (i j : Fin n) :
    (N.flatten r o).req i j = negPlace N r i j ⊓ pre (moved N r o i j) n := by
  rw [pre_all]
  unfold ExtendedSTNU.flatten negPlace moved
  dsimp only
  by_cases h : r i = r j
  · simp [h]
  · simp only [h, ite_false, ite_and]

private theorem flatNeg_triple (h : Holds w ws σ s) (h1 : Fits w 1) (i j : Fin n) :
    HT w s (flatNeg ((⟨n, m, ws⟩, i), j)) 4 fun _ t =>
      Holds w ws { σ with P := set2 σ.P i j (negPlace σ.net σ.root i j) } t := by
  unfold flatNeg
  refine rd (h.lt_root i) (h.root i) <| rd (h.lt_root j) (h.root j) <|
    rd (h.lt_req i j) (h.req i j) ?_
  have hv : (if (σ.root i : ℕ) = σ.root j then 1 else
      if encodeDist (σ.net.req i j) % 2 = 1 then encodeDist (σ.net.req i j) else 1) =
        encodeDist (negPlace σ.net σ.root i j) := by
    rw [codd_eq, negPlace]
    simp only [Fin.val_inj]
    split_ifs <;> simp
  rw [hv]
  refine h.wr_P i j ?_
  unfold negPlace
  split_ifs
  exacts [fit_top h1, h.req i j ▸ h.fit _, fit_top h1]

private theorem flatMove_triple (h : Holds w ws σ s) (hw : Room w (n * M)) (hbd : NetBd σ.net M)
    (ho : OffBd M σ.off) (y j : Fin n) :
    HT w s (flatMove ((⟨n, m, ws⟩, y), j)) 8 fun _ t =>
      Holds w ws { σ with
        P := set2 σ.P (σ.root y) j
          (σ.P (σ.root y) j ⊓ moved σ.net σ.root σ.off (σ.root y) j y) } t := by
  have hadd := hw.add (ho.bd y) ((hbd.req y j).mono (le_mul_of_fin y))
  unfold flatMove
  refine rd (h.lt_root y) (h.root y) <| rd (h.lt_root _) (h.root _) <|
    rd (h.lt_root j) (h.root j) <| rd (h.lt_off y) (h.off y) <| rd (h.lt_req y j) (h.req y j) ?_
  refine cl (h.addT hadd) fun _ _ ⟨e, h₁⟩ => ?_
  subst e
  have hv : (if (σ.root (σ.root y) : ℕ) = σ.root j then 1 else
      if encodeDist (σ.net.req y j) % 2 = 0 then encodeDist ((σ.off y : WithTop ℤ) + σ.net.req y j)
      else 1) = encodeDist (moved σ.net σ.root σ.off (σ.root y) j y) := by
    have he : encodeDist (σ.net.req y j) % 2 = 0 ↔ 0 ≤ σ.net.req y j ∧ σ.net.req y j ≠ ⊤ := by
      rw [← Nat.mod_two_ne_one, Ne, odd_iff, not_or, not_lt]
    simp only [moved, Fin.val_inj, he, ite_true]
    by_cases ht : σ.net.req y j = ⊤
    · simp [ht]
    · simp only [ht, ne_eq, not_false_eq_true, and_true]
      split_ifs <;> simp
  rw [hv]
  refine (h₁.min_P (σ.root y) j ?_).mono (by omega) fun _ _ h => h
  unfold moved
  rw [ite_eq_left rfl]
  split_ifs
  exacts [fit_top (hw.fits.of_le (by omega)), fit_add hadd, fit_top (hw.fits.of_le (by omega))]

/-- The nonnegative requirements move one after the other. -/
private theorem flatMove_loop (h : Holds w ws σ s) (hw : Room w (n * M)) (hbd : NetBd σ.net M)
    (ho : OffBd M σ.off) (hP : σ.P = negPlace σ.net σ.root) :
    HT w s (forRangeProg flatMoveRow ⟨n, m, ws⟩ n) ((8 * n + 1) * n) fun _ t =>
      Holds w ws { σ with P := (σ.net.flatten σ.root σ.off).req } t := by
  set g := moved σ.net σ.root σ.off with hg
  refine loop (fun y t => Holds w ws { σ with P := fun i j => σ.P i j ⊓ pre (g i j) y } t)
    (by simpa using h) (fun y t ht => ?_) fun t ht => ht.cast (by
      congr 1; funext i j; rw [flatten_req, hP])
  unfold flatMoveRow
  refine rd ht.pos rfl ?_
  refine (loop (c := 8) (fun j t => Holds w ws { σ with
    P := fun i k => σ.P i k ⊓ pre (g i k) (if k.val < j then y + 1 else y) } t)
    (by simpa using ht) (fun j t ht => ?_) fun t ht => ht.cast (by simp)).mono
      (show 8 * n ≤ _ by omega) fun _ _ h => h
  refine (flatMove_triple ht hw hbd ho y j).mono le_rfl fun _ _ h₁ => h₁.cast ?_
  congr 1
  funext i k
  unfold set2
  by_cases hk : k = j
  · subst hk
    by_cases hi : i = σ.root y
    · subst hi
      simp [pre_succ _ y.isLt, inf_assoc, hg]
    · have : g i k y = ⊤ := by simp [hg, moved, Ne.symm hi]
      simp [hi, pre_succ _ y.isLt, this]
  · have : k.val ≠ j.val := fun h => hk (Fin.ext h)
    simp only [hk, and_false, ite_false]
    congr 2
    exact if_congr (by omega) rfl rfl

private theorem copyReq_triple (h : Holds w ws σ s) (i j : Fin n) :
    HT w s (copyReq ((⟨n, m, ws⟩, i), j)) 2 fun _ t =>
      Holds w ws { σ with net := { σ.net with req := set2 σ.net.req i j (σ.P i j) } } t := by
  unfold copyReq
  exact rd (h.lt_P i j) (h.P i j) (h.wr_req i j (h.P i j ▸ h.fit _))

private theorem flatWait_triple (h : Holds w ws σ s) (h1 : Fits w 1) (x : Fin n) (k : Fin m) :
    HT w s (flatWait ((⟨n, m, ws⟩, x), k)) 4 fun _ t =>
      Holds w ws { σ with net := { σ.net with
        wait := set2 σ.net.wait x k
          (if σ.root x = σ.root (σ.net.act k) then ⊤ else σ.net.wait x k) } } t := by
  unfold flatWait
  refine rd (h.lt_act k) (h.act k) <| rd (h.lt_root x) (h.root x) <| rd (h.lt_root _) (h.root _) ?_
  simp only [Fin.val_inj]
  split_ifs
  · exact h.wr_wait x k (v := ⊤) (fit_top h1)
  · exact .pure (h.cast (by rw [set2_eq_self]))

/-- A bound for the memory operations of `flattenProg`. -/
def flattenCost (n m : ℕ) : ℕ :=
  1 + n + (9 * m + 1) * n + (4 * n + 1) * n + (8 * n + 1) * n + (2 * n + 1) * n + (4 * m + 1) * n

/-- The first time-points of the groups and the times since then. -/
abbrev groupRoots (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : (Fin n → Fin n) × (Fin n → ℤ) :=
  N.roots (List.finRange m) n

/-- The flattened network, for the groups that `groupRoots` finds. -/
abbrev flat (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : ExtendedSTNU (Fin n) (Fin m) ℤ :=
  N.flatten (groupRoots N).1 (groupRoots N).2

theorem groupRoots_isRooting {N : ExtendedSTNU (Fin n) (Fin m) ℤ} (hD : N.IsDispatchable)
    (hN : N.WellFormed) : N.IsRooting (groupRoots N).1 (groupRoots N).2 :=
  have ⟨_, hρ, hn⟩ := hD.exists_rank hN
  STNU.isRooting_roots hρ (List.mem_finRange ·) fun x => (hn x).trans_eq (Fintype.card_fin n)

private theorem offBd_groupRoots {N : ExtendedSTNU (Fin n) (Fin m) ℤ} (hD : N.IsDispatchable)
    (hN : N.WellFormed) (hbd : NetBd N M) : OffBd M (groupRoots N).2 := fun x =>
  have ⟨_, hρ, hn⟩ := hD.exists_rank hN
  off_bd hN hbd hρ (fun x => (hn x).trans_eq (Fintype.card_fin n)) (STNU.roots_up _ _ x)

theorem bd_groupRoots {N : ExtendedSTNU (Fin n) (Fin m) ℤ} (hD : N.IsDispatchable)
    (hN : N.WellFormed) (hbd : NetBd N M) (x : Fin n) : Bd (n * M) ((groupRoots N).2 x) :=
  (offBd_groupRoots hD hN hbd).bd x

theorem NetBd.flat {N : ExtendedSTNU (Fin n) (Fin m) ℤ} (hbd : NetBd N M) (hD : N.IsDispatchable)
    (hN : N.WellFormed) : NetBd (flat N) (n * M) := hbd.flatten (offBd_groupRoots hD hN hbd)

/-- The first phase of the program flattens the network in place. -/
theorem flattenProg_triple (h : Holds w ws σ s) (hw : Room w (n * M)) (hn : Fits w n)
    (hbd : NetBd σ.net M) (hD : σ.net.IsDispatchable) (hN : σ.net.WellFormed) (ho : σ.off = 0) :
    HT w s (flattenProg ⟨n, m, ws⟩) (flattenCost n m) fun _ t => ∃ P,
      Holds w ws { σ with
        net := flat σ.net
        P := P
        root := (groupRoots σ.net).1
        off := (groupRoots σ.net).2 } t := by
  obtain ⟨ρ, hρ, hρn⟩ := hD.exists_rank hN
  have hb := offBd_groupRoots hD hN hbd
  unfold flattenProg flattenCost
  refine rd h.pos rfl ?_
  refine cl (initRoot_loop h hn) fun _ _ h₁ => ?_
  refine cl (rootRounds_loop h₁ hw hbd hN hρ (by simpa using hρn) rfl ho) fun _ _ h₂ => ?_
  refine cl (fill_loop (c := 4) (row := flatNegRow) (cell := flatNeg)
    (τ := fun A => { σ with P := A, root := (groupRoots σ.net).1, off := (groupRoots σ.net).2 })
    (F := negPlace σ.net (groupRoots σ.net).1) (fun _ => rfl)
    (fun h i j _ => flatNeg_triple h (hw.fits.of_le (by omega)) i j) h₂) fun _ _ h₃ => ?_
  refine cl (flatMove_loop h₃ hw hbd hb rfl) fun _ _ h₃ => ?_
  refine cl (fill_loop (c := 2) (row := copyReqRow) (cell := copyReq)
    (τ := fun A => { σ with
      net := { σ.net with req := A }
      P := (flat σ.net).req
      root := (groupRoots σ.net).1
      off := (groupRoots σ.net).2 })
    (F := (flat σ.net).req) (fun _ => rfl)
    (fun h i j _ => copyReq_triple h i j) h₃) fun _ _ h₄ => ?_
  refine (fill_loop (c := 4) (row := flatWaitRow) (cell := flatWait)
    (τ := fun A => { σ with
      net := { σ.net with req := (flat σ.net).req, wait := A }
      P := (flat σ.net).req
      root := (groupRoots σ.net).1
      off := (groupRoots σ.net).2 })
    (A := σ.net.wait) (F := (flat σ.net).wait) (fun _ => rfl)
    (fun h x k e => (flatWait_triple h (hw.fits.of_le (by omega)) x k).mono le_rfl
      fun _ _ h => h.cast (by dsimp only at e ⊢; rw [e]; rfl)) h₄).mono (by omega)
    fun _ _ h => ⟨_, h⟩
end Cslib.Algorithms.WordRAM.EntryRemoval
