/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.ForRange
public import CslibFrontier.Computability.WordRAM.Realization.Signed
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases

/-!
# Laying out a network in memory

Loops that write the arrays of the upper-case checker from the words of a network. Every loop writes
one array, in linear time.

## Main results

* `TemporalNetworks.rowsProg_spec`: a row of records without edges for every link.
* `TemporalNetworks.lowersProg_spec`: the lower-case edges.
* `TemporalNetworks.linksProg_spec`: the seven words of every link.
* `TemporalNetworks.marksProg_spec`: the marks of the ends and of the unfinished links.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

/-! ### Rows without edges -/

private theorem three_updates (mem : ℕ → ℕ) (a x y z : ℕ) :
    let mem' := Function.update (Function.update (Function.update mem a x) (a + 1) y) (a + 2) z
    (mem' a = x ∧ mem' (a + 1) = y ∧ mem' (a + 2) = z) ∧
      ∀ b, b < a ∨ a + 3 ≤ b → mem' b = mem b := by
  refine ⟨⟨?_, ?_, ?_⟩, fun b hb => ?_⟩ <;> simp only [Function.update_apply] <;>
    repeat rw [ite_eq_right (by omega)]
  all_goals simp

private def rowBody (x : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((dst, q), p) := x
  Memory.write (dst + 3 * p) p
  Memory.write (dst + 3 * p + 1) q
  Memory.write (dst + 3 * p + 2) 1

private def rowSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((dst, _), p) := x
  Fits w (dst + 3 * p + 2) ∧ dst + 3 * p + 2 < s.frontier

private theorem realizes_rowBody :
    Realizes .exact rowBody WordEncoding.encode (WordEncoding.encode (α := Unit)) rowSafe
      (fun _ _ => 0) := by
  unfold rowBody
  realize
  all_goals
    rcases d with ⟨⟨dst, q⟩, p⟩
    obtain ⟨h₁, h₂⟩ := h
    try dsimp only at *
    first | omega | exact h₁.of_le (by omega)

/-- A row for every link: from every time-point `p` a record `(p, q, ⊤)` into the time-point `q`
that is stored for the link. -/
private def rowsBody (x : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((src, dst, n), k) := x
  let q ← Memory.read (src + 4 * k)
  forRangeProg rowBody (dst + 3 * (k * n), q) n

private def rowsBodySafe (w : ℕ) (x : (ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((src, dst, n), k) := x
  src + 4 * k < s.frontier ∧ Fits w (dst + 3 * (k * n)) ∧
    forRangeSafe rowBody rowSafe w (dst + 3 * (k * n), s.mem (src + 4 * k)) n s

private theorem realizes_rowsBody :
    Realizes .exact rowsBody WordEncoding.encode (WordEncoding.encode (α := Unit)) rowsBodySafe
      (fun _ _ => 0) := by
  have hrow := realizes_forRangeProg realizes_rowBody fun ⟨⟨_, _⟩, _⟩ t => by
    rw [rowBody, memoryCost_bind']; exact Nat.le_add_right 1 _
  unfold rowsBody
  realize [hrow]
  all_goals
    rcases d with ⟨⟨src, dst, n⟩, k⟩
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hfr := hmem.frontier_fits
    dsimp only at *
    first | exact h₃ | exact h₂.of_le (by omega) | exact hfr.of_le (by omega)

/-- The rows of `m` links. The numbers are the address of the time-point of the first link, that of
the rows, and the numbers of time-points and links. -/
def rowsProg : (ℕ × ℕ × ℕ) × ℕ → Memory.Prog Unit
  | (env, m) => forRangeProg rowsBody env m

/-- What the machine code of `rowsProg` needs. -/
def rowsSafe (w : ℕ) : (ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | (env, m), s => forRangeSafe rowsBody rowsBodySafe w env m s

/-- Uniform `Realizes .exact` certificate for `rowsProg`. -/
theorem realizes_rowsProg :
    Realizes .exact rowsProg WordEncoding.encode (WordEncoding.encode (α := Unit)) rowsSafe
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_rowsBody fun ⟨⟨_, _, _⟩, _⟩ t => by
    rw [rowsBody, memoryCost_bind']; exact Nat.le_add_right 1 _

theorem rowsProg_spec {w src dst n m : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (h : src + 4 * m ≤ dst + 3) (hdst : dst + 3 * (m * n) ≤ s.frontier) (h1 : Fits w 1) :
    rowsSafe w ((src, dst, n), m) s ∧
      Memory.FramedTriple w s (rowsProg ((src, dst, n), m)) ((3 * n + 1) * m)
        (Set.Ico dst (dst + 3 * (m * n))) fun _ t => t.frontier = s.frontier ∧
          ∀ k < m, ∀ p < n, t.mem (dst + 3 * (k * n + p)) = p ∧
            t.mem (dst + 3 * (k * n + p) + 1) = s.mem (src + 4 * k) ∧
            t.mem (dst + 3 * (k * n + p) + 2) = 1 := by
  refine forRangeProg_framed (fun k t => t.frontier = s.frontier ∧
    ∀ j < k, ∀ p < n, t.mem (dst + 3 * (j * n + p)) = p ∧
      t.mem (dst + 3 * (j * n + p) + 1) = s.mem (src + 4 * j) ∧
      t.mem (dst + 3 * (j * n + p) + 2) = 1) ⟨rfl, by simp⟩ (fun k hk t ⟨hf, ht⟩ hmod => ?_)
    fun t ht _ => ht
  have hsrc : t.mem (src + 4 * k) = s.mem (src + 4 * k) :=
    hmod.2 _ (by omega) (by rw [Set.mem_Ico]; omega)
  have hkm : k * n + n ≤ m * n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n hk
  have hfr := hwf.frontier_fits
  obtain ⟨hsafe, hrow⟩ := forRangeProg_framed (w := w) (s := t) (body := rowBody)
    (bodySafe := rowSafe) (env := (dst + 3 * (k * n), s.mem (src + 4 * k))) (n := n) (c := 3)
    (S := Set.Ico (dst + 3 * (k * n)) (dst + 3 * (k * n + n)))
    (Q := fun u => u.frontier = t.frontier ∧ ∀ p < n, u.mem (dst + 3 * (k * n + p)) = p ∧
      u.mem (dst + 3 * (k * n + p) + 1) = s.mem (src + 4 * k) ∧
      u.mem (dst + 3 * (k * n + p) + 2) = 1)
    (fun i u => u.frontier = t.frontier ∧ ∀ p < i, u.mem (dst + 3 * (k * n + p)) = p ∧
      u.mem (dst + 3 * (k * n + p) + 1) = s.mem (src + 4 * k) ∧
      u.mem (dst + 3 * (k * n + p) + 2) = 1) ⟨rfl, by simp⟩ (fun i hi u ⟨hfu, hu⟩ _ => by
      refine ⟨⟨hfr.of_le (by omega), by omega⟩, ?_⟩
      unfold rowBody
      dsimp only
      refine .write_bind_of_mem (by omega) (hfr.of_le (by omega)) (by rw [Set.mem_Ico]; omega) ?_
      refine .write_bind_of_mem (by dsimp only; omega) (hwf.mem_fits _)
        (by rw [Set.mem_Ico]; omega) ?_
      refine .write (by dsimp only; omega) h1 (by rw [Set.mem_Ico]; omega) ⟨hfu, fun p hp => ?_⟩
      obtain ⟨h₁, h₂⟩ := three_updates u.mem (dst + 3 * (k * n) + 3 * i) i (s.mem (src + 4 * k)) 1
      dsimp only at h₁ h₂ ⊢
      rw [show dst + 3 * (k * n + p) = dst + 3 * (k * n) + 3 * p by omega]
      by_cases hpi : p = i
      · subst hpi
        exact h₁
      · rw [h₂ _ (by omega), h₂ _ (by omega), h₂ _ (by omega),
          show dst + 3 * (k * n) + 3 * p = dst + 3 * (k * n + p) by omega]
        exact hu p (by omega))
    fun u hu _ => hu
  refine ⟨⟨by omega, hfr.of_le (by omega), by rwa [hsrc]⟩, ?_⟩
  unfold rowsBody
  refine .read_bind (by omega) ?_
  rw [hsrc]
  obtain ⟨hvh, hc, hm, hfu, hu⟩ := framedTriple_iff_realization.mp hrow
  refine framedTriple_iff_realization.mpr ⟨hvh, hc, hm.mono fun a ha => ?_, hfu.trans hf,
    fun j hj p hp => ?_⟩
  · rw [Set.mem_Ico] at ha ⊢
    omega
  · by_cases hjk : j = k
    · subst hjk
      exact hu p hp
    · have hjn : j * n + n ≤ k * n := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right n (by omega)
      have hkeep (a : ℕ) (ha : a < dst + 3 * (k * n)) :=
        hm.2 a (by omega) (by rw [Set.mem_Ico]; omega)
      rw [hkeep _ (by omega), hkeep _ (by omega), hkeep _ (by omega)]
      exact ht j (by omega) p hp

/-! ### The lower-case edges -/

private def lowersBody (x : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((src, dst), k) := x
  let a ← Memory.read (src + 4 * k)
  let b ← Memory.read (src + 4 * k + 1)
  let l ← Memory.read (src + 4 * k + 2)
  Memory.write (dst + 3 * k) a
  Memory.write (dst + 3 * k + 1) b
  Memory.write (dst + 3 * k + 2) l

private def lowersBodySafe (_ : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((src, dst), k) := x
  src + 4 * k + 2 < s.frontier ∧ dst + 3 * k + 2 < s.frontier

private theorem realizes_lowersBody :
    Realizes .exact lowersBody WordEncoding.encode (WordEncoding.encode (α := Unit)) lowersBodySafe
      (fun _ _ => 0) := by
  unfold lowersBody
  realize
  all_goals
    rcases d with ⟨⟨src, dst⟩, k⟩
    obtain ⟨h₁, h₂⟩ := h
    have hfr := hmem.frontier_fits
    dsimp only at *
    first | omega | exact hfr.of_le (by omega)

/-- The lower-case edges of `m` links. The numbers are the address of the links in the input, that
of the edges, and the number of links. -/
def lowersProg : (ℕ × ℕ) × ℕ → Memory.Prog Unit
  | (env, m) => forRangeProg lowersBody env m

/-- What the machine code of `lowersProg` needs. -/
def lowersSafe (w : ℕ) : (ℕ × ℕ) × ℕ → Memory.State → Prop
  | (env, m), s => forRangeSafe lowersBody lowersBodySafe w env m s

/-- Uniform `Realizes .exact` certificate for `lowersProg`. -/
theorem realizes_lowersProg :
    Realizes .exact lowersProg WordEncoding.encode (WordEncoding.encode (α := Unit)) lowersSafe
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_lowersBody fun ⟨⟨_, _⟩, _⟩ t => by
    rw [lowersBody, memoryCost_bind']; exact Nat.le_add_right 1 _

theorem lowersProg_spec {w src dst m : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (h : src + 4 * m ≤ dst) (hdst : dst + 3 * m ≤ s.frontier) :
    lowersSafe w ((src, dst), m) s ∧
      Memory.FramedTriple w s (lowersProg ((src, dst), m)) (6 * m) (Set.Ico dst (dst + 3 * m))
        fun _ t => t.frontier = s.frontier ∧ ∀ k < m, t.mem (dst + 3 * k) = s.mem (src + 4 * k) ∧
          t.mem (dst + 3 * k + 1) = s.mem (src + 4 * k + 1) ∧
          t.mem (dst + 3 * k + 2) = s.mem (src + 4 * k + 2) := by
  refine forRangeProg_framed (fun k t => t.frontier = s.frontier ∧
    ∀ j < k, t.mem (dst + 3 * j) = s.mem (src + 4 * j) ∧
      t.mem (dst + 3 * j + 1) = s.mem (src + 4 * j + 1) ∧
      t.mem (dst + 3 * j + 2) = s.mem (src + 4 * j + 2)) ⟨rfl, by simp⟩
    (fun k hk t ⟨hf, ht⟩ hmod => ⟨⟨by omega, by omega⟩, ?_⟩) fun t ht _ => ht
  have hsrc (a : ℕ) (ha : a < dst) : t.mem a = s.mem a :=
    hmod.2 _ (by omega) (by rw [Set.mem_Ico]; omega)
  unfold lowersBody
  refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega) ?_))
  rw [hsrc _ (by omega), hsrc _ (by omega), hsrc _ (by omega)]
  refine .write_bind_of_mem (by omega) (hwf.mem_fits _) (by rw [Set.mem_Ico]; omega) ?_
  refine .write_bind_of_mem (by dsimp only; omega) (hwf.mem_fits _) (by rw [Set.mem_Ico]; omega) ?_
  refine .write (by dsimp only; omega) (hwf.mem_fits _) (by rw [Set.mem_Ico]; omega)
    ⟨hf, fun j hj => ?_⟩
  obtain ⟨h₁, h₂⟩ := three_updates t.mem (dst + 3 * k) (s.mem (src + 4 * k))
    (s.mem (src + 4 * k + 1)) (s.mem (src + 4 * k + 2))
  dsimp only at h₁ h₂ ⊢
  by_cases hjk : j = k
  · subst hjk; exact h₁
  · rw [h₂ _ (by omega), h₂ _ (by omega), h₂ _ (by omega)]
    exact ht j (by omega)

/-! ### The words of the links -/

/-- What the loop over the records of the links reads and writes. -/
structure LinksArgs where
  /-- The address of the links in the input. -/
  src : ℕ
  /-- The address of the records. -/
  dst : ℕ
  /-- The address of the rows of edges into the ends. -/
  into : ℕ
  /-- The address of the rows of edges into the activations. -/
  start : ℕ
  /-- The number of time-points. -/
  n : ℕ

/-- The five words of `LinksArgs`. -/
word_enc_structure linksArgsWords : LinksArgs where
  src : wordWords,
  dst : wordWords,
  into : wordWords,
  start : wordWords,
  n : wordWords

instance : WordEncoding LinksArgs := ⟨5, linksArgsWords⟩

private def linksBody (x : LinksArgs × ℕ) : Memory.Prog Unit := do
  let (⟨src, dst, into, start, n⟩, k) := x
  let a ← Memory.read (src + 4 * k)
  let b ← Memory.read (src + 4 * k + 1)
  let l ← Memory.read (src + 4 * k + 2)
  let u ← Memory.read (src + 4 * k + 3)
  let l' ← signedNegProg l
  let g ← signedSubProg (u, l)
  Memory.write (dst + 7 * k) b
  Memory.write (dst + 7 * k + 1) a
  Memory.write (dst + 7 * k + 2) (into + 3 * (k * n))
  Memory.write (dst + 7 * k + 3) (start + 3 * (k * n))
  Memory.write (dst + 7 * k + 4) u
  Memory.write (dst + 7 * k + 5) l'
  Memory.write (dst + 7 * k + 6) g

private def linksBodySafe (w : ℕ) (x : LinksArgs × ℕ) (s : Memory.State) : Prop :=
  let (⟨src, dst, into, start, n⟩, k) := x
  src + 4 * k + 3 < s.frontier ∧ dst + 7 * k + 6 < s.frontier ∧ Fits w (into + 3 * (k * n)) ∧
    Fits w (start + 3 * (k * n)) ∧ Fits w (s.mem (src + 4 * k + 3) + s.mem (src + 4 * k + 2) + 2)

private theorem realizes_linksBody :
    Realizes .exact linksBody WordEncoding.encode (WordEncoding.encode (α := Unit)) linksBodySafe
      (fun _ _ => 0) := by
  unfold linksBody
  realize [signedNegProg_realizes, signedSubProg_realizes]
  all_goals
    rcases d with ⟨⟨src, dst, into, start, n⟩, k⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    have hfr := hmem.frontier_fits
    try dsimp only at *
    first | omega | exact hfr.of_le (by omega) | exact h₃.of_le (by omega) |
      exact h₅.of_le (by omega)

/-- The seven words of `m` links. -/
def linksProg : LinksArgs × ℕ → Memory.Prog Unit
  | (env, m) => forRangeProg linksBody env m

/-- What the machine code of `linksProg` needs. -/
def linksSafe (w : ℕ) : LinksArgs × ℕ → Memory.State → Prop
  | (env, m), s => forRangeSafe linksBody linksBodySafe w env m s

/-- Uniform `Realizes .exact` certificate for `linksProg`. -/
theorem realizes_linksProg :
    Realizes .exact linksProg WordEncoding.encode (WordEncoding.encode (α := Unit)) linksSafe
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_linksBody fun ⟨⟨_, _, _, _, _⟩, _⟩ t => by
    rw [linksBody, memoryCost_bind']; exact Nat.le_add_right 1 _

private theorem seven_updates (mem : ℕ → ℕ) (a x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℕ) :
    let mem' := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update mem a x₀) (a + 1) x₁) (a + 2) x₂) (a + 3) x₃) (a + 4) x₄)
      (a + 5) x₅) (a + 6) x₆
    (∀ i : Fin 7, mem' (a + i) = ![x₀, x₁, x₂, x₃, x₄, x₅, x₆] i) ∧
      ∀ b, b < a ∨ a + 7 ≤ b → mem' b = mem b := by
  refine ⟨fun i => ?_, fun b hb => ?_⟩
  · fin_cases i <;> simp
  · simp only [Function.update_apply]
    repeat rw [ite_eq_right (by omega)]

theorem linksProg_spec {w src dst into start n m W : ℕ} {l u : ℕ → ℤ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : src + 4 * m ≤ dst) (hdst : dst + 7 * m ≤ s.frontier)
    (hinto : Fits w (into + 3 * (m * n))) (hstart : Fits w (start + 3 * (m * n)))
    (hl : ∀ k < m, s.mem (src + 4 * k + 2) = Signed.encode (l k) ∧ (l k).natAbs ≤ W)
    (hu : ∀ k < m, s.mem (src + 4 * k + 3) = Signed.encode (u k) ∧ (u k).natAbs ≤ W)
    (hw : Fits w (4 * W + 4)) :
    linksSafe w (⟨src, dst, into, start, n⟩, m) s ∧
      Memory.FramedTriple w s (linksProg (⟨src, dst, into, start, n⟩, m)) (11 * m)
        (Set.Ico dst (dst + 7 * m)) fun _ t => t.frontier = s.frontier ∧
          ∀ k < m, ∀ i : Fin 7, t.mem (dst + 7 * k + i) =
            ![s.mem (src + 4 * k + 1), s.mem (src + 4 * k), into + 3 * (k * n),
              start + 3 * (k * n), Signed.encode (u k), Signed.encode (-l k),
              Signed.encode (u k - l k)] i := by
  refine forRangeProg_framed (fun k t => t.frontier = s.frontier ∧
    ∀ j < k, ∀ i : Fin 7, t.mem (dst + 7 * j + i) =
      ![s.mem (src + 4 * j + 1), s.mem (src + 4 * j), into + 3 * (j * n),
        start + 3 * (j * n), Signed.encode (u j), Signed.encode (-l j),
        Signed.encode (u j - l j)] i) ⟨rfl, by simp⟩ (fun k hk t ⟨hf, ht⟩ hmod => ?_)
    fun t ht _ => ht
  have hsrc (a : ℕ) (ha : a < dst) : t.mem a = s.mem a :=
    hmod.2 _ (by omega) (by rw [Set.mem_Ico]; omega)
  obtain ⟨hlk, hlW⟩ := hl k hk
  obtain ⟨huk, huW⟩ := hu k hk
  have hkm : k * n ≤ m * n := Nat.mul_le_mul_right n hk.le
  have b₁ := Signed.encode_le_two_mul_add_one hlW
  have b₂ := Signed.encode_le_two_mul_add_one huW
  have b₃ := Signed.encode_le_two_mul_add_one (show (-l k).natAbs ≤ W by omega)
  have b₄ := Signed.encode_le_two_mul_add_one (show (u k - l k).natAbs ≤ 2 * W by omega)
  refine ⟨⟨by omega, by omega, hinto.of_le (by omega), hstart.of_le (by omega), ?_⟩, ?_⟩
  · rw [hsrc _ (by omega), hsrc _ (by omega), hlk, huk]
    exact hw.of_le (by omega)
  have hneg := Memory.FramedTriple.of_readOnly (validHistory_signedNegProg w t _)
    (clientState_signedNegProg t _) (clientResult_signedNegProg t (l k))
    (memoryCost_signedNegProg _ t).le
  have hsub := Memory.FramedTriple.of_readOnly (validHistory_signedSubProg w t _)
    (clientState_signedSubProg t _) (clientResult_signedSubProg t (u k) (l k))
    (memoryCost_signedSubProg _ t).le
  unfold linksBody
  refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega)
    (.read_bind (by omega) ?_)))
  rw [hsrc _ (by omega), hsrc _ (by omega), hsrc _ (by omega), hsrc _ (by omega), hlk, huk]
  refine Memory.FramedTriple.mono (c := 0 + (0 + 7)) (.bind_same
    ((hneg.frame_mono (Set.empty_subset _)).mono le_rfl fun v t' ⟨hv, ht'⟩ => ?_)) le_rfl
    fun _ _ => id
  rw [hv, ht']
  refine .bind_same ((hsub.frame_mono (Set.empty_subset _)).mono le_rfl fun v t' ⟨hv, ht'⟩ => ?_)
  rw [hv, ht']
  refine .write_bind_of_mem (by omega) (hwf.mem_fits _) (by rw [Set.mem_Ico]; omega) ?_
  refine .write_bind_of_mem (by dsimp only; omega) (hwf.mem_fits _) (by rw [Set.mem_Ico]; omega) ?_
  refine .write_bind_of_mem (by dsimp only; omega) (hinto.of_le (by omega))
    (by rw [Set.mem_Ico]; omega) ?_
  refine .write_bind_of_mem (by dsimp only; omega) (hstart.of_le (by omega))
    (by rw [Set.mem_Ico]; omega) ?_
  refine .write_bind_of_mem (by dsimp only; omega) (hw.of_le (by omega))
    (by rw [Set.mem_Ico]; omega) ?_
  refine .write_bind_of_mem (by dsimp only; omega) (hw.of_le (by omega))
    (by rw [Set.mem_Ico]; omega) ?_
  refine .write (by dsimp only; omega) (hw.of_le (by omega)) (by rw [Set.mem_Ico]; omega)
    ⟨hf, fun j hj i => ?_⟩
  obtain ⟨h₁, h₂⟩ := seven_updates t.mem (dst + 7 * k) (s.mem (src + 4 * k + 1))
    (s.mem (src + 4 * k)) (into + 3 * (k * n)) (start + 3 * (k * n)) (Signed.encode (u k))
    (Signed.encode (-l k)) (Signed.encode (u k - l k))
  dsimp only at h₁ h₂ ⊢
  by_cases hjk : j = k
  · subst hjk
    exact h₁ i
  · rw [h₂ _ (by omega)]
    exact ht j (by omega) i

/-! ### The marks -/

private def marksBody (x : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((src, ends, todo), k) := x
  let q ← Memory.read (src + 4 * k + 1)
  Memory.write (ends + q) 1
  Memory.write (todo + k) 1

private def marksBodySafe (_ : ℕ) (x : (ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((src, ends, todo), k) := x
  src + 4 * k + 1 < s.frontier ∧ ends + s.mem (src + 4 * k + 1) < s.frontier ∧
    todo + k < s.frontier

private theorem realizes_marksBody :
    Realizes .exact marksBody WordEncoding.encode (WordEncoding.encode (α := Unit)) marksBodySafe
      (fun _ _ => 0) := by
  unfold marksBody
  realize
  all_goals
    rcases d with ⟨⟨src, ends, todo⟩, k⟩
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hfr := hmem.frontier_fits
    try dsimp only at *
    first | omega | exact hfr.of_le (by omega)

/-- Mark the ends of `m` links, and mark every link as unfinished. The numbers are the address of
the links in the input, those of the two arrays of marks, and the number of links. -/
def marksProg : (ℕ × ℕ × ℕ) × ℕ → Memory.Prog Unit
  | (env, m) => forRangeProg marksBody env m

/-- What the machine code of `marksProg` needs. -/
def marksSafe (w : ℕ) : (ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | (env, m), s => forRangeSafe marksBody marksBodySafe w env m s

/-- Uniform `Realizes .exact` certificate for `marksProg`. -/
theorem realizes_marksProg :
    Realizes .exact marksProg WordEncoding.encode (WordEncoding.encode (α := Unit)) marksSafe
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_marksBody fun ⟨⟨_, _, _⟩, _⟩ t => by
    rw [marksBody, memoryCost_bind']; exact Nat.le_add_right 1 _

theorem marksProg_spec {w src ends todo n m : ℕ} {s : Memory.State} (h : src + 4 * m ≤ ends)
    (hends : ends + n ≤ todo) (htodo : todo + m ≤ s.frontier) (h1 : Fits w 1)
    (hz : ∀ q < n, s.mem (ends + q) = 0) (hq : ∀ k < m, s.mem (src + 4 * k + 1) < n) :
    marksSafe w ((src, ends, todo), m) s ∧
      Memory.FramedTriple w s (marksProg ((src, ends, todo), m)) (3 * m)
        (Set.Ico ends (todo + m)) fun _ t => t.frontier = s.frontier ∧
          (∀ q < n, t.mem (ends + q) = 0 ↔ ∀ k < m, s.mem (src + 4 * k + 1) ≠ q) ∧
          ∀ k < m, t.mem (todo + k) = 1 := by
  refine forRangeProg_framed (fun k t => t.frontier = s.frontier ∧
    (∀ q < n, t.mem (ends + q) = 0 ↔ ∀ j < k, s.mem (src + 4 * j + 1) ≠ q) ∧
      ∀ j < k, t.mem (todo + j) = 1) ⟨rfl, fun q hq => by simp [hz q hq], by simp⟩
    (fun k hk t ⟨hf, he, ht⟩ hmod => ?_) fun t ht _ => ht
  have hsrc : t.mem (src + 4 * k + 1) = s.mem (src + 4 * k + 1) :=
    hmod.2 _ (by omega) (by rw [Set.mem_Ico]; omega)
  have hqk := hq k hk
  refine ⟨⟨by omega, by rw [hsrc]; omega, by omega⟩, ?_⟩
  unfold marksBody
  refine .read_bind (by omega) ?_
  rw [hsrc]
  refine .write_bind_of_mem (by omega) h1 (by rw [Set.mem_Ico]; omega) ?_
  refine .write (by dsimp only; omega) h1 (by rw [Set.mem_Ico]; omega) ⟨hf, fun q hqn => ?_,
    fun j hj => ?_⟩ <;> dsimp only
  · rw [Function.update_of_ne (by omega)]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]
    by_cases hqq : s.mem (src + 4 * k + 1) = q
    · subst hqq; simp
    · rw [Function.update_of_ne (by omega), he q hqn]
      simp [hqq]
  · by_cases hjk : j = k
    · subst hjk; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ht j (by omega)

end Cslib.Algorithms.WordRAM.TemporalNetworks
