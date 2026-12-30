/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.List.InsertIdx
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind

/-!
# Product, transposition, and range-splicing laws for `ProbComp.eval ∘ List.mapM`

Provides general semantic fusion, Fubini-transposition, and index-splicing laws for independent
`ProbComp` traversals built with `List.mapM`, complementing
`CslibFrontier/Languages/Probabilistic/Traverse.lean`.

## Main results

* `Cslib.ProbComp.eval_mapM_bind_zip`: fusing a `List.mapM` draw followed by a `List.zip`
  dependent `List.mapM` draw into one coordinatewise paired traversal.
* `Cslib.ProbComp.eval_mapM_bind_zip_snd`: projecting the dependent output of `eval_mapM_bind_zip`.
* `Cslib.ProbComp.eval_mapM_bind_snd`: factoring a `List.mapM` of `f a >>= g` into two sequential
  `List.mapM` traversals.
* `Cslib.ProbComp.eval_mapM_pair`, `Cslib.ProbComp.eval_mapM_pair_bind`: pairing two independent
  `List.mapM` traversals over the same input list.
* `Cslib.ProbComp.eval_mapM_split_three`: splitting a coordinatewise 3-tuple `List.mapM` into
  three independent `List.mapM` traversals.
* `Cslib.ProbComp.eval_mapM_fuse_three`, `Cslib.ProbComp.eval_mapM_fuse_three_pack`: fusing three
  independent per-index `List.mapM` draws conditioned on a base per-index `List.mapM` draw into
  one per-index traversal (raw tuple or packed record form).
* `Cslib.ProbComp.eval_mapM_transpose`: transposing two nested independent `List.mapM` traversals
  (`rows × cols` to `cols × rows`).
* `Cslib.ProbComp.eval_mapM_range_splice`: splicing a designated index `i < Q` out of a
  `List.range Q` traversal into `List.insertIdx i`.
-/

public section

namespace Cslib.ProbComp

open Cslib.Probability

/-- Fusing a `List.mapM` draw followed by a `List.zip` dependent `List.mapM` draw into a single
coordinatewise paired `List.mapM`. -/
theorem eval_mapM_bind_zip {α β γ : Type} (l : List α)
    (f : α → ProbComp β) (g : α → β → ProbComp γ) :
    ProbComp.eval (do
      let xs ← l.mapM f
      let ys ← (l.zip xs).mapM fun p => g p.1 p.2
      pure (xs, ys)) =
    (ProbComp.eval (l.mapM fun a => do
      let x ← f a
      let y ← g a x
      pure (x, y))).map fun ps => (ps.map Prod.fst, ps.map Prod.snd) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mapM_cons, List.zip_cons_cons, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    have ih' := congrArg (PMF.map fun p : List β × List γ => (x :: p.1, y :: p.2)) ih
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.map, List.map_cons] using ih'

/-- Dependent output projection of `eval_mapM_bind_zip`: sampling `xs ← l.mapM f` then traversing
`l.zip xs` with `g` equals traversing `l` with `fun a => f a >>= g a`. -/
theorem eval_mapM_bind_zip_snd {α β γ : Type} (l : List α)
    (f : α → ProbComp β) (g : α → β → ProbComp γ) :
    (ProbComp.eval (l.mapM f)).bind (fun xs =>
      ProbComp.eval ((l.zip xs).mapM fun p => g p.1 p.2)) =
    ProbComp.eval (l.mapM fun a => f a >>= g a) := by
  have h := congrArg (PMF.map Prod.snd) (eval_mapM_bind_zip l f g)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp,
    Function.comp_def] at h
  rw [show (ProbComp.eval (l.mapM f)).bind (fun xs =>
      (ProbComp.eval ((l.zip xs).mapM fun p => g p.1 p.2)).bind (fun ys => PMF.pure ys)) =
      (ProbComp.eval (l.mapM f)).bind (fun xs =>
        ProbComp.eval ((l.zip xs).mapM fun p => g p.1 p.2)) by simp [PMF.bind_pure]] at h
  rw [h, ← ProbComp.eval_map, List.map_mapM]
  congr 1
  exact List.mapM_congr_left fun a _ => by
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]

/-- Factoring `l.mapM (fun a => f a >>= g)` into `xs ← l.mapM f` followed by `xs.mapM g`. -/
theorem eval_mapM_bind_snd {α β γ : Type} (l : List α)
    (f : α → ProbComp β) (g : β → ProbComp γ) :
    ProbComp.eval (l.mapM fun a => f a >>= g) =
    (ProbComp.eval (l.mapM f)).bind fun xs => ProbComp.eval (xs.mapM g) := by
  rw [← eval_mapM_bind_zip_snd l f (fun _ b => g b)]
  refine PMF.bind_congr_on_support _ _ _ fun xs hxs => ?_
  have hlen : xs.length = l.length :=
    ((ProbComp.mem_support_mapM_iff _ _ _).mp hxs).length_eq.symm
  conv_rhs => rw [← List.map_snd_zip (l₁ := l) (l₂ := xs) hlen.le, List.mapM_map]
  rfl

/-- Pairing two independent `List.mapM` traversals over the same input list into one paired
traversal. -/
theorem eval_mapM_pair {α β γ : Type} (l : List α)
    (f : α → ProbComp β) (g : α → ProbComp γ) :
    (ProbComp.eval (l.mapM f)).bind (fun xs =>
      (ProbComp.eval (l.mapM g)).map fun ys => (xs, ys)) =
    (ProbComp.eval (l.mapM fun a => do
      let x ← f a
      let y ← g a
      pure (x, y))).map fun ps => (ps.map Prod.fst, ps.map Prod.snd) := by
  rw [← eval_mapM_bind_zip l f (fun a _ => g a)]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun xs hxs => ?_
  have hlen : xs.length = l.length :=
    ((ProbComp.mem_support_mapM_iff _ _ _).mp hxs).length_eq.symm
  have hz : (l.zip xs).mapM (fun p => g p.1) = l.mapM g := by
    conv_rhs => rw [← List.map_fst_zip (l₁ := l) (l₂ := xs) hlen.symm.le, List.mapM_map]
    rfl
  rw [hz, PMF.map]
  rfl

/-- Continuation form of `eval_mapM_pair` for pairing two independent `List.mapM` draws. -/
theorem eval_mapM_pair_bind {α β γ δ : Type} (l : List α)
    (f : α → ProbComp β) (g : α → ProbComp γ) (k : List β → List γ → PMF δ) :
    (ProbComp.eval (l.mapM f)).bind (fun xs => (ProbComp.eval (l.mapM g)).bind fun ys => k xs ys) =
    (ProbComp.eval (l.mapM fun a => do let x ← f a; let y ← g a; pure (x, y))).bind fun ps =>
      k (ps.map Prod.fst) (ps.map Prod.snd) := by
  simpa only [pmf_norm] using congrArg (fun μ => μ.bind fun p => k p.1 p.2) (eval_mapM_pair l f g)

/-- Splitting a coordinatewise 3-tuple `List.mapM` into three independent `List.mapM` traversals. -/
theorem eval_mapM_split_three {α β₁ β₂ β₃ γ : Type} (l : List α)
    (g₁ : α → ProbComp β₁) (g₂ : α → ProbComp β₂) (g₃ : α → ProbComp β₃)
    (pack : β₁ → β₂ → β₃ → γ) :
    ProbComp.eval (l.mapM fun a => do
      let v₁ ← g₁ a
      let v₂ ← g₂ a
      let v₃ ← g₃ a
      pure (pack v₁ v₂ v₃)) =
    (ProbComp.eval (l.mapM g₁)).bind fun a₁ =>
      (ProbComp.eval (l.mapM g₂)).bind fun a₂ =>
        (ProbComp.eval (l.mapM g₃)).map fun a₃ =>
          (List.zip a₁ (List.zip a₂ a₃)).map fun (x, y, z) => pack x y z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mapM_cons, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun v₁ _ => ?_
    conv_lhs =>
      arg 2
      ext v₂
      arg 2
      ext v₃
      rw [ih]
      simp only [pmf_norm]
    conv_lhs =>
      arg 2
      ext v₂
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun a₁ _ =>
      PMF.bind_congr_on_support _ _ _ fun v₂ _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun a₂ _ =>
      PMF.bind_congr_on_support _ _ _ fun v₃ _ =>
      PMF.bind_congr_on_support _ _ _ fun a₃ _ => by simp

private theorem eval_mapM_cons_cols {α β γ : Type} (cols : List β) (r : α) (rs : List α)
    (f : α → β → ProbComp γ) :
    ProbComp.eval (cols.mapM fun c => do
      let h ← f r c
      let t ← rs.mapM fun r' => f r' c
      pure (h :: t)) =
    (ProbComp.eval (cols.mapM (f r))).bind fun row0 =>
      (ProbComp.eval (cols.mapM fun c => rs.mapM fun r' => f r' c)).map fun rest =>
        List.zipWith List.cons row0 rest := by
  have h := congrArg (PMF.map fun p : List γ × List (List γ) => List.zipWith List.cons p.1 p.2)
    (eval_mapM_pair cols (f r) (fun c => rs.mapM fun r' => f r' c))
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
  rw [h]
  have hzipEq : ∀ ps : List (γ × List γ),
      List.zipWith List.cons (ps.map Prod.fst) (ps.map Prod.snd) =
        ps.map fun p => p.1 :: p.2 := fun ps => by
    induction ps with
    | nil => rfl
    | cons _ _ ihp => simp [ihp]
  simp only [hzipEq, ← ProbComp.eval_map, List.map_mapM]
  congr 1
  exact List.mapM_congr_left fun c _ => by simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-- Transposing two nested independent `List.mapM` traversals (`rows × cols` to `cols × rows`). -/
theorem eval_mapM_transpose {α β γ : Type} (default : γ) (rows : List α) (cols : List β)
    (f : α → β → ProbComp γ) :
    ProbComp.eval (rows.mapM fun r => cols.mapM (f r)) =
      (ProbComp.eval (cols.mapM fun c => rows.mapM fun r => f r c)).map
        fun mat => (List.range rows.length).map fun i => mat.map fun col => col.getD i default := by
  induction rows with
  | nil =>
    simp only [List.mapM_nil, ProbComp.eval_pure, List.length_nil, List.range_zero, List.map_nil]
    exact (PMF.map_const _ _).symm
  | cons r rs ih =>
    simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [eval_mapM_cons_cols cols r rs f]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun row0 hrow0 => ?_
    rw [ih, PMF.bind_map]
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun rest hrest => ?_
    have hlen0 : row0.length = cols.length :=
      ((ProbComp.mem_support_mapM_iff _ _ _).mp hrow0).length_eq.symm
    have hlenR : rest.length = cols.length :=
      ((ProbComp.mem_support_mapM_iff _ _ _).mp hrest).length_eq.symm
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def]
    congr 1
    refine congrArg₂ List.cons ?_ ?_
    · refine List.ext_getElem (by simp [hlen0, hlenR]) fun j _ _ => by
        simp [List.getD_eq_getElem?_getD]
    · refine List.ext_getElem (by simp) fun i _ _ =>
        List.ext_getElem (by simp [hlen0, hlenR]) fun j _ _ => by
          simp [List.getD_eq_getElem?_getD]

private theorem range_splice_split {Q i : ℕ} (hi : i < Q) :
    List.range Q = List.range i ++ i :: ((List.range (Q - i - 1)).map (i + 1 + ·)) := by
  refine List.ext_getElem (by simp; omega) fun k h₁ _ => ?_
  have hk : k < Q := by simpa using h₁
  rw [List.getElem_range]
  by_cases hki : k < i
  · rw [List.getElem_append_left (by simp [hki]), List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_cons, List.length_range]
    split_ifs with heq
    · omega
    · simp only [List.getElem_map, List.getElem_range]; omega

/-- Splicing a designated coordinate `i < Q` out of a `List.range Q` traversal into
`List.insertIdx i`. -/
theorem eval_mapM_range_splice {β : Type} {Q i : ℕ} (hi : i < Q)
    (slotProg : ℕ → ProbComp β) (X : ProbComp β) :
    ProbComp.eval ((List.range Q).mapM fun j => if j = i then X else slotProg j) =
    ((ProbComp.eval ((List.range i).mapM slotProg)).bind fun front =>
      (ProbComp.eval (((List.range (Q - i - 1)).map (i + 1 + ·)).mapM slotProg)).map fun back =>
        front ++ back).bind fun others =>
      (ProbComp.eval X).map fun v => others.insertIdx i v := by
  let prog (j : ℕ) := if j = i then X else slotProg j
  have h1 := ProbComp.eval_mapM_splice prog (List.range i) i
    ((List.range (Q - i - 1)).map (i + 1 + ·))
  rw [← range_splice_split hi] at h1
  have hfront : (List.range i).mapM prog = (List.range i).mapM slotProg :=
    List.mapM_congr_left fun j hj => by simp [prog, Nat.ne_of_lt (List.mem_range.mp hj)]
  have hback : ((List.range (Q - i - 1)).map (i + 1 + ·)).mapM prog =
      ((List.range (Q - i - 1)).map (i + 1 + ·)).mapM slotProg :=
    List.mapM_congr_left fun j hj => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hj
      simp [prog, show i + 1 + k ≠ i by omega]
  rw [← h1, hfront, hback]
  simp only [prog, ↓reduceIte, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun front hfront' => ?_
  have hfl : front.length = i := by
    simpa [List.length_range] using
      ((ProbComp.mem_support_mapM_iff _ _ _).mp hfront').length_eq.symm
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun back _ =>
    PMF.bind_congr_on_support _ _ _ fun v _ => ?_
  have hins : (front ++ back).insertIdx i v = front ++ v :: back := by
    rw [List.insertIdx_eq_take_append_cons_drop v (by simp [hfl]),
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  dsimp only [Function.comp_def]
  rw [hins]

/-- Fusing three independent `List.range Q` traversals conditioned on a shared base traversal
`ps ← (List.range Q).mapM base` into one coordinatewise traversal. -/
theorem eval_mapM_fuse_three {α β₁ β₂ β₃ : Type} (d : α) (Q : ℕ)
    (base : ℕ → ProbComp α)
    (g₁ : ℕ → α → ProbComp β₁)
    (g₂ : ℕ → α → ProbComp β₂)
    (g₃ : ℕ → α → ProbComp β₃) :
    (ProbComp.eval ((List.range Q).mapM base)).bind (fun ps =>
      (ProbComp.eval ((List.range Q).mapM fun i => g₁ i (ps.getD i d))).bind fun a₁ =>
        (ProbComp.eval ((List.range Q).mapM fun i => g₂ i (ps.getD i d))).bind fun a₂ =>
          (ProbComp.eval ((List.range Q).mapM fun i => g₃ i (ps.getD i d))).map fun a₃ =>
            (a₁, a₂, a₃)) =
    (ProbComp.eval ((List.range Q).mapM fun i => do
      let p ← base i
      let v₁ ← g₁ i p
      let v₂ ← g₂ i p
      let v₃ ← g₃ i p
      pure (v₁, v₂, v₃))).map fun ls =>
        (ls.map (fun (x, _, _) => x), ls.map (fun (_, y, _) => y),
          ls.map (fun (_, _, z) => z)) := by
  let body (i : ℕ) (p : α) : ProbComp (β₁ × β₂ × β₃) := do
    let v₁ ← g₁ i p; let v₂ ← g₂ i p; let v₃ ← g₃ i p; pure (v₁, v₂, v₃)
  change _ = (ProbComp.eval ((List.range Q).mapM fun i => base i >>= body i)).map _
  rw [← eval_mapM_bind_zip_snd (List.range Q) base body, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ps hps => ?_
  have hpsL : ps.length = Q := by
    simpa [List.length_range] using ((ProbComp.mem_support_mapM_iff _ _ _).mp hps).length_eq.symm
  have hZip : (List.range Q).zip ps = (List.range Q).map fun i => (i, ps.getD i d) :=
    List.ext_getElem (by simp [hpsL]) fun i hi _ => by
      have hiQ : i < Q := by simpa [hpsL] using hi
      simp [List.getD_eq_getElem?_getD, hiQ, hpsL]
  rw [hZip, List.mapM_map]
  change _ = (ProbComp.eval ((List.range Q).mapM fun i => body i (ps.getD i d))).map _
  rw [eval_mapM_split_three]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun a₁ ha₁ =>
    PMF.bind_congr_on_support _ _ _ fun a₂ ha₂ =>
    PMF.bind_congr_on_support _ _ _ fun a₃ ha₃ => ?_
  have h1L : a₁.length = Q := by
    simpa [List.length_range] using ((ProbComp.mem_support_mapM_iff _ _ _).mp ha₁).length_eq.symm
  have h2L : a₂.length = Q := by
    simpa [List.length_range] using ((ProbComp.mem_support_mapM_iff _ _ _).mp ha₂).length_eq.symm
  have h3L : a₃.length = Q := by
    simpa [List.length_range] using ((ProbComp.mem_support_mapM_iff _ _ _).mp ha₃).length_eq.symm
  have hSnd := List.map_snd_zip (l₁ := a₁) (l₂ := List.zip a₂ a₃) (by simp [h1L, h2L, h3L])
  have hM1 : (List.zip a₁ (List.zip a₂ a₃)).map (fun (x, _, _) => x) = a₁ :=
    List.map_fst_zip (by simp [h1L, h2L, h3L])
  have hM2 : (List.zip a₁ (List.zip a₂ a₃)).map (fun (_, y, _) => y) = a₂ := by
    simpa [List.map_map, Function.comp_def] using
      (congrArg (List.map Prod.fst) hSnd).trans (List.map_fst_zip (by omega))
  have hM3 : (List.zip a₁ (List.zip a₂ a₃)).map (fun (_, _, z) => z) = a₃ := by
    simpa [List.map_map, Function.comp_def] using
      (congrArg (List.map Prod.snd) hSnd).trans (List.map_snd_zip (by omega))
  simp only [Function.comp_def, List.map_map, hM1, hM2, hM3]

/-- Record-packing corollary of `eval_mapM_fuse_three` for any 3-field constructor `pack` with
left-inverse projections `un₁, un₂, un₃`. -/
theorem eval_mapM_fuse_three_pack {α β₁ β₂ β₃ γ δ : Type} (d : α) (Q : ℕ)
    (base : ℕ → ProbComp α)
    (g₁ : ℕ → α → ProbComp β₁)
    (g₂ : ℕ → α → ProbComp β₂)
    (g₃ : ℕ → α → ProbComp β₃)
    (pack : β₁ → β₂ → β₃ → γ) (un₁ : γ → β₁) (un₂ : γ → β₂) (un₃ : γ → β₃)
    (h₁ : ∀ x y z, un₁ (pack x y z) = x)
    (h₂ : ∀ x y z, un₂ (pack x y z) = y)
    (h₃ : ∀ x y z, un₃ (pack x y z) = z)
    (final : List β₁ → List β₂ → List β₃ → δ) :
    (ProbComp.eval ((List.range Q).mapM base)).bind (fun ps =>
      (ProbComp.eval ((List.range Q).mapM fun i => g₁ i (ps.getD i d))).bind fun a₁ =>
        (ProbComp.eval ((List.range Q).mapM fun i => g₂ i (ps.getD i d))).bind fun a₂ =>
          (ProbComp.eval ((List.range Q).mapM fun i => g₃ i (ps.getD i d))).map fun a₃ =>
            final a₁ a₂ a₃) =
    (ProbComp.eval ((List.range Q).mapM fun i => do
      let p ← base i; let v₁ ← g₁ i p; let v₂ ← g₂ i p; let v₃ ← g₃ i p
      pure (pack v₁ v₂ v₃))).map fun ls =>
        final (ls.map un₁) (ls.map un₂) (ls.map un₃) := by
  have h := congrArg (PMF.map fun t => final t.1 t.2.1 t.2.2)
    (eval_mapM_fuse_three d Q base g₁ g₂ g₃)
  simp only [pmf_norm, Function.comp_def] at h
  refine h.trans ?_
  have hMap : ((List.range Q).mapM fun i => do
      let p ← base i
      let v₁ ← g₁ i p
      let v₂ ← g₂ i p
      let v₃ ← g₃ i p
      pure (pack v₁ v₂ v₃)) =
      (List.map fun (t : β₁ × β₂ × β₃) => pack t.1 t.2.1 t.2.2) <$>
      ((List.range Q).mapM fun i => do
        let p ← base i
        let v₁ ← g₁ i p
        let v₂ ← g₂ i p
        let v₃ ← g₃ i p
        pure (v₁, v₂, v₃)) := by
    rw [List.map_mapM]
    exact List.mapM_congr_left fun _ _ => by
      simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  rw [hMap, ProbComp.eval_map, PMF.map_comp]
  congr 1
  funext ls
  simp only [Function.comp_def, List.map_map, h₁, h₂, h₃]

end Cslib.ProbComp
