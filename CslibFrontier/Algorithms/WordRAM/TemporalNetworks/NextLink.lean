/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseReduction
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.Signed.WithTop
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Signed
import CslibFrontier.Tactic.Realize

/-!
# The next link

After a round of `STNU.rounds` for a link, the next one is the first unfinished link whose
activation blocks it. If the stack is empty, the next one is the first unfinished link. Both
programs look at all links. They answer `0` if there is none, and `j + 1` for the link `j`.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.firstTodoProg_spec`: the first unfinished link.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.blockingProg_spec`: the first one that blocks.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_firstTodoProg` and
  `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_blockingProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed
open Cslib.Algorithms.TemporalNetworks

variable {n m : ℕ}

/-- The answer for a link, or for none. -/
@[expose] def linkWord : Option (Fin m) → ℕ
  | none => 0
  | some j => j + 1

private theorem fold_first {Env : Type} {body : (Env × ℕ) × ℕ → Memory.Prog ℕ}
    {bodySafe : ℕ → (Env × ℕ) × ℕ → Memory.State → Prop} {w c : ℕ} {env : Env} {s : Memory.State}
    (P : Fin m → Prop) [DecidablePred P]
    (hfound : ∀ (j : Fin m) (i : ℕ), bodySafe w ((env, j), i + 1) s ∧
      Memory.FramedTriple w s (body ((env, j), i + 1)) c ∅ fun r t => r = i + 1 ∧ t = s)
    (hnone : ∀ j : Fin m, bodySafe w ((env, j), 0) s ∧
      Memory.FramedTriple w s (body ((env, j), 0)) c ∅ fun r t =>
        r = (if P j then (j : ℕ) + 1 else 0) ∧ t = s) :
    forRangeFoldSafe body bodySafe w env m 0 s ∧
      Memory.FramedTriple w s (forRangeFoldProg body env m 0) (c * m) ∅ fun r t =>
        r = linkWord ((List.finRange m).find? (P ·)) ∧ t = s := by
  refine forRangeFoldProg_framed (fun i acc t => t = s ∧
      acc = linkWord (((List.finRange m).take i).find? (P ·)))
    ⟨rfl, by simp [linkWord]⟩ (fun i hi acc t ⟨ht, hacc⟩ _ => ?_)
    fun acc t ⟨ht, hacc⟩ _ => ⟨by rwa [List.take_of_length_le (by simp)] at hacc, ht⟩
  subst ht hacc
  have hnext : ((List.finRange m).take (i + 1)).find? (P ·) =
      (((List.finRange m).take i).find? (P ·)).or (if P ⟨i, hi⟩ then some ⟨i, hi⟩ else none) := by
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.find?_append]
    simp [List.find?_singleton]
  rw [hnext]
  cases ((List.finRange m).take i).find? (P ·) with
  | none =>
    obtain ⟨h₁, h₂⟩ := hnone ⟨i, hi⟩
    exact ⟨h₁, h₂.mono le_rfl fun r t ⟨hr, ht⟩ => ⟨ht, by
      rw [hr]; split_ifs <;> simp [linkWord]⟩⟩
  | some j =>
    obtain ⟨h₁, h₂⟩ := hfound ⟨i, hi⟩ j
    exact ⟨h₁, h₂.mono le_rfl fun r t ⟨hr, ht⟩ => ⟨ht, by simp [hr, linkWord]⟩⟩

/-! ### The first unfinished link -/

private def firstTodoBody (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((todo, j), acc) := x
  let v ← Memory.read (todo + j)
  if acc ≠ 0 then pure acc else
  if v = 0 then pure 0 else pure (j + 1)

private def firstTodoBodySafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((todo, j), _) := x
  todo + j < s.frontier ∧ Fits w (j + 1)

private theorem realizes_firstTodoBody :
    Realizes .exact firstTodoBody WordEncoding.encode WordEncoding.encode firstTodoBodySafe
      (fun _ _ => 0) := by
  unfold firstTodoBody
  realize
  all_goals
    rcases d with ⟨⟨todo, j⟩, acc⟩
    obtain ⟨h₁, h₂⟩ := h
    have hfr := hmem.frontier_fits
    dsimp only at *
    first | omega | exact hfr.of_le (by omega)

/-- The first link with a mark, among `count` links. -/
def firstTodoProg : ℕ × ℕ → Memory.Prog ℕ
  | (todo, count) => forRangeFoldProg firstTodoBody todo count 0

/-- What the machine code of `firstTodoProg` needs. -/
def firstTodoSafe (w : ℕ) : ℕ × ℕ → Memory.State → Prop
  | (todo, count), s => forRangeFoldSafe firstTodoBody firstTodoBodySafe w todo count 0 s

/-- Uniform `Realizes .exact` certificate for `firstTodoProg`. -/
theorem realizes_firstTodoProg :
    Realizes .exact firstTodoProg WordEncoding.encode WordEncoding.encode firstTodoSafe
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_firstTodoBody fun ⟨⟨_, _⟩, _⟩ _ => by
    rw [firstTodoBody, memoryCost_bind']; exact Nat.le_add_right 1 _
  unfold firstTodoProg
  realize [hloop]
  exact h

/-- **The first unfinished link**, if the marks are those of the unfinished links. -/
theorem firstTodoProg_spec {w todo : ℕ} {s : Memory.State} (hf : todo + m ≤ s.frontier)
    (hm : Fits w (m + 1)) :
    firstTodoSafe w (todo, m) s ∧
      Memory.FramedTriple w s (firstTodoProg (todo, m)) m ∅ fun r t =>
        r = linkWord ((List.finRange m).find? fun j : Fin m => s.mem (todo + j) ≠ 0) ∧ t = s := by
  have h := fold_first (w := w) (c := 1) (s := s) (env := todo) (body := firstTodoBody)
    (bodySafe := firstTodoBodySafe) (fun j : Fin m => s.mem (todo + j) ≠ 0)
    (fun j i => ⟨⟨by omega, hm.of_le (by omega)⟩, by
      unfold firstTodoBody
      framed_triple⟩)
    fun j => ⟨⟨by omega, hm.of_le (by omega)⟩, by
      unfold firstTodoBody
      by_cases hj : s.mem (todo + j) = 0 <;> framed_triple [hj] <;>
        simp [hj]⟩
  rw [one_mul] at h
  exact h

/-! ### The first link that blocks -/

/-- What the test for a link that blocks reads. -/
structure BlockingArgs where
  /-- The address of the marks of the unfinished links. -/
  todo : ℕ
  /-- The address of the records of the links. -/
  links : ℕ
  /-- The address of the row of edges. -/
  row : ℕ
  /-- The code of the length that an edge of the row is compared with. -/
  bound : ℕ

/-- The four words of `BlockingArgs`. -/
word_enc_structure blockingArgsWords : BlockingArgs where
  todo : wordWords,
  links : wordWords,
  row : wordWords,
  bound : wordWords

instance : WordEncoding BlockingArgs := ⟨4, blockingArgsWords⟩

private def blockingBody (x : (BlockingArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((⟨todo, links, row, g⟩, j), acc) := x
  let v ← Memory.read (todo + j)
  if acc ≠ 0 then pure acc else
  if v = 0 then pure 0 else
  let a ← Memory.read (links + 7 * j + 1)
  let d ← Memory.read (row + 3 * a + 2)
  if d = 1 then pure 0 else if SignedLtWord d g then pure (j + 1) else pure 0

private def blockingBodySafe (w : ℕ) (x : (BlockingArgs × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((⟨todo, links, row, _⟩, j), _) := x
  todo + j < s.frontier ∧ links + 7 * j + 1 < s.frontier ∧
    row + 3 * s.mem (links + 7 * j + 1) + 2 < s.frontier ∧ Fits w (j + 2)

private theorem realizes_blockingBody :
    Realizes .exact blockingBody WordEncoding.encode WordEncoding.encode blockingBodySafe
      (fun _ _ => 0) := by
  unfold blockingBody
  realize
  all_goals
    rcases d with ⟨⟨⟨todo, links, row, g⟩, j⟩, acc⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hfr := hmem.frontier_fits
    try dsimp only
    first | omega | exact hfr.of_le (by omega)

/-- The first link with a mark whose activation has an edge shorter than `g` in a row, among
`count` links. -/
def blockingProg : BlockingArgs × ℕ → Memory.Prog ℕ
  | (env, count) => forRangeFoldProg blockingBody env count 0

/-- What the machine code of `blockingProg` needs. -/
def blockingSafe (w : ℕ) : BlockingArgs × ℕ → Memory.State → Prop
  | (env, count), s => forRangeFoldSafe blockingBody blockingBodySafe w env count 0 s

/-- Uniform `Realizes .exact` certificate for `blockingProg`. -/
theorem realizes_blockingProg :
    Realizes .exact blockingProg WordEncoding.encode WordEncoding.encode blockingSafe
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_blockingBody fun ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ _ => by
    rw [blockingBody, memoryCost_bind']; exact Nat.le_add_right 1 _
  unfold blockingProg
  realize [hloop]
  exact h

/-- **The first link that blocks.** The row has the edges `d`. -/
theorem blockingProg_spec {w todo links row : ℕ} {N : STNU (Fin n) (Fin m) ℤ}
    {d : Fin n → WithTop ℤ} {g : ℤ} {s : Memory.State}
    (hact : ∀ j : Fin m, s.mem (links + 7 * j + 1) = N.act j)
    (hrow : ∀ p : Fin n, s.mem (row + 3 * p + 2) = Signed.encodeDist (d p))
    (hf : todo + m ≤ s.frontier) (hlinks : links + 7 * m ≤ s.frontier)
    (hrowf : row + 3 * n ≤ s.frontier) (hm : Fits w (m + 1)) :
    let x : BlockingArgs × ℕ := (⟨todo, links, row, Signed.encode g⟩, m)
    blockingSafe w x s ∧
      Memory.FramedTriple w s (blockingProg x) (3 * m) ∅ fun r t =>
        r = linkWord ((List.finRange m).find? fun j : Fin m =>
          s.mem (todo + j) ≠ 0 ∧ d (N.act j) < (g : WithTop ℤ)) ∧ t = s := by
  intro x
  have hsafe (j : Fin m) (acc : ℕ) :
      blockingBodySafe w ((⟨todo, links, row, Signed.encode g⟩, j), acc) s := by
    have := (N.act j).isLt
    exact ⟨by omega, by omega, by rw [hact]; omega, hm.of_le (by omega)⟩
  refine fold_first (fun j : Fin m => s.mem (todo + j) ≠ 0 ∧ d (N.act j) < (g : WithTop ℤ))
    (fun j i => ⟨hsafe j _, by unfold blockingBody; framed_triple⟩) fun j => ⟨hsafe j _, ?_⟩
  have h₁ := hact j
  have h₂ := hrow (N.act j)
  unfold blockingBody
  by_cases hj : s.mem (todo + j) = 0
  · framed_triple [hj]
    simp [hj]
  · cases e : d (N.act j) with
    | top =>
      rw [e, Signed.encodeDist_top] at h₂
      framed_triple [hj, h₁, h₂]
      simp
    | coe v =>
      have h₃ := Signed.encode_ne_one v
      rw [e, Signed.encodeDist_coe] at h₂
      by_cases hv : v < g
      · have := (signedLtWord_iff v g).mpr hv
        framed_triple [hj, h₁, h₂, h₃, this]
        simp [hj, hv]
      · have := (signedLtWord_iff v g).not.mpr hv
        framed_triple [hj, h₁, h₂, h₃, this]
        simp [hv]

end Cslib.Algorithms.WordRAM.TemporalNetworks
