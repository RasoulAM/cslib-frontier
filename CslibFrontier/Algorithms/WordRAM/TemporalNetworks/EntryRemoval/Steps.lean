/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Rows

/-!
# The steps of a round of the entry-removal program

`fillT_triple` and `fillQ_triple` compute the row of a time-point in each table from the rows of
the finished time-points. An entry that is `⊤` costs one operation, and any other entry one pass
over the row. The loops for negative entries are the same for both tables (`stepNegRow_loop`).
-/

public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.WordRAM.Signed (encodeDist)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}

/-- One more entry of a row that is lowered in place. -/
private theorem set2_inf_row {p : ℕ} (A : Fin n → Fin p → WithTop ℤ) (F : Fin p → WithTop ℤ)
    (x : Fin n) (y : Fin p) :
    set2 (fun i j => if i = x ∧ j.val < y.val then A x j ⊓ F j else A i j) x y (A x y ⊓ F y) =
      fun i j => if i = x ∧ j.val < y.val + 1 then A x j ⊓ F j else A i j :=
  set2_row A (fun j => A x j ⊓ F j) x y

/-! ### Negative entries -/

section StepNeg
variable {p base : ℕ} {τ : (Fin n → Fin p → WithTop ℤ) → St n m} {r : Fin n → WithTop ℤ}
  (hrd : ∀ {A s}, Holds w ws (τ A) s → ∀ (z : Fin n) (y : Fin p),
    base + z * p + y < s.frontier ∧ s.mem (base + z * p + y) = encodeDist (A z y))
  (hmin : ∀ {A s}, Holds w ws (τ A) s → ∀ (x : Fin n) (y : Fin p) {v}, Fits w (encodeDist v) →
    HT w s (minAt (base + x * p + y) (encodeDist v)) 2 fun _ t =>
      Holds w ws (τ (set2 A x y (A x y ⊓ v))) t)
  {A : Fin n → Fin p → WithTop ℤ}

include hrd hmin in
/-- The loop of `stepNeg` for a table at `base` with rows of `p` cells. `τ A` is the state in which
the table is `A`. -/
private theorem stepNeg_loop (h : Holds w ws (τ A) s) (hw : Room w (M + b)) {x z : Fin n}
    (hz : z ≠ x) {c : WithTop ℤ} (hc : Bd M c) (hb : ∀ y, Bd b (A z y)) :
    HT w s (forRangeProg stepNeg (⟨n, m, ws⟩, base, p, x, z, encodeDist c) p) (4 * p) fun _ t =>
      Holds w ws (τ (Function.update A x fun y => A x y ⊓ (c + A z y))) t := by
  refine loop (fun k t => Holds w ws (τ fun i j =>
      if i = x ∧ j.val < k then A x j ⊓ (c + A z j) else A i j) t) (by simpa using h)
    (fun y t ht => ?_) fun t ht => ht.cast (by rw [row_eq_update])
  have hadd := hw.add (hc.mono (by omega : M ≤ M + b)) ((hb y).mono (by omega : b ≤ M + b))
  unfold stepNeg
  refine rd (v := encodeDist (A z y)) (hrd ht z y).1 ((hrd ht z y).2.trans (by simp [hz])) ?_
  refine cl (ht.addT hadd) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine (hmin h₁ x y (fit_add hadd)).mono (by omega) fun _ _ h₂ => h₂.cast ?_
  simp only [lt_irrefl, and_false, ite_false]
  rw [set2_inf_row A (fun y => c + A z y) x y]

include hrd hmin in
/-- The loop of `stepNegRow`, for the negative entries `r` of `x`. -/
private theorem stepNegRow_loop (hτ : ∀ A, (τ A).rN = r) (h : Holds w ws (τ A) s)
    (hw : Room w (M + b)) (x : Fin n) (hx : r x = ⊤) (hr : ∀ z, Bd M (r z))
    (hb : ∀ z, z ≠ x → ∀ y, Bd b (A z y)) :
    HT w s (forRangeProg stepNegRow (⟨n, m, ws⟩, base, p, x) n) (1 * n + 4 * p * count r)
      fun _ t => Holds w ws
        (τ (Function.update A x fun y => A x y ⊓ Finset.univ.inf fun z => r z + A z y)) t := by
  rw [← sum_count]
  refine loopSum _ (fun k t => Holds w ws
      (τ (Function.update A x fun y => A x y ⊓ pre (fun z => r z + A z y) k)) t)
    (h.cast (by simp)) (fun z t ht => ?_) fun t ht => ht.cast (by simp only [pre_all])
  unfold stepNegRow
  refine rd (ht.lt_rN z) ((ht.rN z).trans (by rw [hτ])) ?_
  simp only [Signed.encodeDist_eq_one_iff]
  by_cases h₁ : r z = ⊤
  · simp only [h₁, ite_true]
    exact .pure (ht.cast (by simp only [pre_succ _ z.isLt, h₁, top_add, inf_top_eq]))
  · simp only [h₁, ite_false]
    have hz : z ≠ x := fun e => h₁ (e ▸ hx)
    refine (stepNeg_loop hrd hmin ht hw hz (hr z) (by simpa [hz] using hb z hz)).mono (by omega)
      fun _ _ h₂ => h₂.cast ?_
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne hz,
      pre_succ _ z.isLt, inf_assoc]
end StepNeg

/-! ### Waits -/

private theorem stepW_loop (h : Holds w ws σ s) (hw : Room w (M + b)) {x a : Fin n} (ha : a ≠ x)
    (u : Fin n) {c : WithTop ℤ} (hc : Bd M c) (hb : ∀ y, Bd b (σ.T a y))
    (hP : ∀ y, Bd (M + b) (σ.P u y)) :
    HT w s (forRangeProg stepW (⟨n, m, ws⟩, x, a, u, encodeDist c) n) (5 * n) fun _ t =>
      Holds w ws { σ with
        T := Function.update σ.T x fun y => σ.T x y ⊓ (σ.P u y ⊔ (c + σ.T a y)) } t := by
  refine loop (fun k t => Holds w ws { σ with
      T := fun i j =>
        if i = x ∧ j.val < k then σ.T x j ⊓ (σ.P u j ⊔ (c + σ.T a j)) else σ.T i j } t)
    (by simpa using h) (fun y t ht => ?_) fun t ht => ht.cast (by rw [row_eq_update])
  have hadd := hw.add (hc.mono (by omega : M ≤ M + b)) ((hb y).mono (by omega : b ≤ M + b))
  unfold stepW
  refine rd (ht.lt_P u y) (ht.P u y) <|
    rd (v := encodeDist (σ.T a y)) (ht.lt_T a y) ((ht.T a y).trans (by simp [ha])) ?_
  refine cl (ht.addT hadd) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (maxT h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine (h₁.min_T x y (fit_sup (hw.code (hP y)) (fit_add hadd))).mono (by omega)
    fun _ _ h₂ => h₂.cast ?_
  simp only [lt_irrefl, and_false, ite_false]
  rw [set2_inf_row σ.T (fun y => σ.P u y ⊔ (c + σ.T a y)) x y]

private theorem stepWRow_loop (h : Holds w ws σ s) (hw : Room w (M + b)) (x : Fin n)
    (hx : ∀ k, σ.net.wait x k ≠ ⊤ → σ.net.act k ≠ x) (hr : ∀ k, Bd M (σ.net.wait x k))
    (hb : ∀ z, z ≠ x → ∀ y, Bd b (σ.T z y)) (hP : ∀ z y, Bd (M + b) (σ.P z y)) :
    HT w s (forRangeProg stepWRow (⟨n, m, ws⟩, x) m)
      (1 * m + (5 * n + 2) * count (σ.net.wait x)) fun _ t =>
        Holds w ws { σ with
          T := Function.update σ.T x fun y => σ.T x y ⊓ Finset.univ.inf fun k =>
            σ.P (σ.net.tgt k) y ⊔ (σ.net.wait x k + σ.T (σ.net.act k) y) } t := by
  rw [← sum_count]
  refine loopSum _ (fun k t => Holds w ws { σ with
      T := Function.update σ.T x fun y => σ.T x y ⊓
        pre (fun k => σ.P (σ.net.tgt k) y ⊔ (σ.net.wait x k + σ.T (σ.net.act k) y)) k } t)
    (h.cast (by simp)) (fun k t ht => ?_) fun t ht => ht.cast (by simp only [pre_all])
  unfold stepWRow
  refine rd (ht.lt_wait x k) (ht.wait x k) ?_
  simp only [Signed.encodeDist_eq_one_iff]
  by_cases h₁ : σ.net.wait x k = ⊤
  · simp only [h₁, ite_true]
    exact .pure (ht.cast (by
      simp only [pre_succ _ k.isLt, h₁, top_add, sup_top_eq, inf_top_eq]))
  · simp only [h₁, ite_false]
    have ha := hx k h₁
    refine rd (ht.lt_act k) (ht.act k) <| rd (ht.lt_tgt k) (ht.tgt k) ?_
    refine (stepW_loop ht hw ha (σ.net.tgt k) (hr k) (by simpa [ha] using hb _ ha)
      fun y => hP _ y).mono (by omega) fun _ _ h₂ => h₂.cast ?_
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne ha,
      pre_succ _ k.isLt, inf_assoc]

/-! ### The rows -/

private theorem startT_loop (h : Holds w ws σ s) (x : Fin n) :
    HT w s (forRangeProg startT (⟨n, m, ws⟩, x) n) (2 * n) fun _ t =>
      Holds w ws { σ with T := Function.update σ.T x (σ.P x) } t := by
  refine loop (fun k t => Holds w ws { σ with
    T := fun i j => if i = x ∧ j.val < k then σ.P x j else σ.T i j } t) (by simpa using h)
    (fun y t ht => ?_) fun t ht => ht.cast (by rw [row_eq_update])
  unfold startT
  refine rd (ht.lt_P x y) (ht.P x y) ?_
  refine (ht.wr_T x y (ht.P x y ▸ ht.fit _)).mono (by omega) fun _ _ h₁ => h₁.cast ?_
  rw [← set2_row σ.T (σ.P x) x y]

private theorem startQ_loop (h : Holds w ws σ s) (hw : Room w M) (hN : NetBd σ.net M)
    (x : Fin n) :
    HT w s (forRangeProg startQ (⟨n, m, ws⟩, x) m) (5 * m) fun _ t =>
      Holds w ws { σ with
        Q := Function.update σ.Q x fun k => σ.net.wait x k ⊓
          if σ.net.tgt k = x then ((-σ.net.upper k : ℤ) : WithTop ℤ) else ⊤ } t := by
  set F : Fin m → WithTop ℤ := fun k => σ.net.wait x k ⊓
    if σ.net.tgt k = x then ((-σ.net.upper k : ℤ) : WithTop ℤ) else ⊤ with hF
  refine loop (fun k t => Holds w ws { σ with
    Q := fun i j => if i = x ∧ j.val < k then F j else σ.Q i j } t) (by simpa using h)
    (fun k t ht => ?_) fun t ht => ht.cast (by rw [row_eq_update])
  have hFk : Bd M (F k) := (hN.wait x k).inf (by
    split_ifs; exacts [bd_neg (hN.upper k), bd_top])
  have hcode : (if (σ.net.tgt k : ℕ) = x then
      encodeDist (σ.net.wait x k ⊓ ((-σ.net.upper k : ℤ) : WithTop ℤ))
      else encodeDist (σ.net.wait x k)) = encodeDist (F k) := by
    simp only [Fin.val_inj, hF]; split_ifs <;> simp
  unfold startQ
  refine rd (ht.lt_wait x k) (ht.wait x k) <| rd (ht.lt_tgt k) (ht.tgt k) <|
    rd (ht.lt_upp k) (ht.upp k) ?_
  refine cl (ht.negT (hw.succ (hN.upper k))) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (minT h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  dsimp only
  rw [hcode]
  refine (h₁.wr_Q x k (hw.code hFk)).mono (by omega) fun _ _ h₂ => h₂.cast ?_
  rw [← set2_row σ.Q F x k]

/-- What the rows of `x` and the matrix `P` have to be for a new row of the tables. -/
structure Ready (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (σ : St n m) (x : Fin n) (M b : ℕ) :
    Prop where
  net : σ.net = N
  P : σ.P = N.nonnegDist (List.finRange n)
  rN : σ.rN = N.negPart x
  self : N.negPart x x = ⊤
  act k : N.wait x k ≠ ⊤ → N.act k ≠ x
  bd : NetBd N M
  le : n * M ≤ M + b

variable {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {x : Fin n}

private theorem Ready.bdN (h : Ready N σ x M b) (z) : Bd M (σ.rN z) := by
  rw [h.rN]; exact bd_negPart h.bd

private theorem Ready.bdP (h : Ready N σ x M b) (i j) : Bd (M + b) (σ.P i j) := by
  rw [h.P]; exact (bd_nonnegDist (fun _ _ => bd_nonnegPart h.bd) i j).mono h.le

private theorem le_out : Lay.T ⟨n, m, ws⟩ ≤ Lay.Q ⟨n, m, ws⟩ ∧
    Lay.Q ⟨n, m, ws⟩ ≤ Lay.out ⟨n, m, ws⟩ := by
  constructor <;> dsimp only [Lay.T, Lay.Q, Lay.done, Lay.rowN, Lay.rowP, Lay.root, Lay.off,
    Lay.out] <;> omega

theorem fillT_triple (h : Holds w ws σ s) (hw : Room w (M + b))
    (hf : Fits w (Lay.out ⟨n, m, ws⟩)) (hR : Ready N σ x M b) (hT : ∀ i j, Bd b (σ.T i j)) :
    HT w s (fillT ⟨n, m, ws⟩ x)
      (3 * n + m + 1 + 4 * n * count (N.negPart x) + (5 * n + 2) * count (N.wait x)) fun _ t =>
        Holds w ws { σ with T := Function.update σ.T x (nextT N σ.T x) } t := by
  obtain rfl := hR.net
  have hx : σ.rN x = ⊤ := by rw [hR.rN, hR.self]
  unfold fillT
  refine wr h.lt_out (hf.of_le (le_out.1.trans le_out.2)) ?_
  refine cl (startT_loop (h.setOut (hf.of_le (le_out.1.trans le_out.2))) x) fun _ _ h₁ => ?_
  rw [← hR.rN]
  refine cl (stepNegRow_loop (τ := fun A => { σ with T := A }) (r := σ.rN) (p := n)
    (base := Lay.T ⟨n, m, ws⟩) (fun h z y => ⟨h.lt_T z y, h.T z y⟩)
    (fun h x y _ hv => h.min_T x y hv) (fun _ => rfl) h₁ hw x hx hR.bdN
    fun z hz y => by simpa [hz] using hT z y) fun _ _ h₂ => ?_
  refine (stepWRow_loop h₂ hw x hR.act (hR.bd.wait x)
    (fun z hz y => by simpa [hz] using hT z y) hR.bdP).mono (by dsimp only; omega)
    fun _ _ h₃ => h₃.cast ?_
  congr 1
  simp only [Function.update_idem, Function.update_self]
  congr 1
  funext y
  rw [nextT, ← hR.P, ← hR.rN]
  congr 1
  · congr 1
    refine Finset.inf_congr rfl fun z _ => ?_
    by_cases hz : z = x
    · rw [hz, hx, top_add, top_add]
    · rw [Function.update_of_ne hz]
  · refine Finset.inf_congr rfl fun k _ => ?_
    by_cases hk : σ.net.wait x k = ⊤
    · rw [hk, top_add, top_add]
    · rw [Function.update_of_ne (hR.act k hk)]

theorem fillQ_triple (h : Holds w ws σ s) (hw : Room w (M + b))
    (hf : Fits w (Lay.out ⟨n, m, ws⟩)) (hR : Ready N σ x M b) (hQ : ∀ i k, Bd b (σ.Q i k)) :
    HT w s (fillQ ⟨n, m, ws⟩ x) (n + 5 * m + 1 + 4 * m * count (N.negPart x)) fun _ t =>
      Holds w ws { σ with Q := Function.update σ.Q x (nextQ N σ.Q x) } t := by
  obtain rfl := hR.net
  have hx : σ.rN x = ⊤ := by rw [hR.rN, hR.self]
  unfold fillQ
  refine wr h.lt_out (hf.of_le le_out.2) ?_
  refine cl (startQ_loop (h.setOut (hf.of_le le_out.2)) (hw.mono (by omega)) hR.bd x)
    fun _ _ h₁ => ?_
  rw [← hR.rN]
  refine (stepNegRow_loop (τ := fun A => { σ with Q := A }) (r := σ.rN) (p := m)
    (base := Lay.Q ⟨n, m, ws⟩) (fun h z y => ⟨h.lt_Q z y, h.Q z y⟩)
    (fun h x y _ hv => h.min_Q x y hv) (fun _ => rfl) h₁ hw x hx hR.bdN
    fun z hz y => by simpa [hz] using hQ z y).mono (by omega) fun _ _ h₂ => h₂.cast ?_
  congr 1
  simp only [Function.update_idem, Function.update_self]
  congr 1
  funext k
  rw [nextQ, ← hR.rN]
  congr 1
  refine Finset.inf_congr rfl fun z _ => ?_
  by_cases hz : z = x
  · rw [hz, hx, top_add, top_add]
  · rw [Function.update_of_ne hz]
end Cslib.Algorithms.WordRAM.EntryRemoval
