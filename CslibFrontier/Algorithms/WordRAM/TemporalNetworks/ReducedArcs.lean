/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseArcs
public import CslibFrontier.Computability.WordRAM.Realization.RecordAppend
public import CslibFrontier.Computability.WordRAM.Realization.Signed
public import CslibFrontier.Computability.WordRAM.Signed.WithTop
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Writing the arcs of the upper-case checker's searches

`reducedArcsProg` goes through edge records and appends the arcs of a search with their reduced
lengths. Both searches use it, on the ordinary and on the lower-case edges: an edge has the same
reduced length in both, since one search goes against the edges and the other one negates the
potential.

The same program writes the first distances of the search for a link. They are the reduced lengths
of the edges into the end of the link, written as arcs of the source vertex.

## Main definitions

* `Cslib.Algorithms.WordRAM.TemporalNetworks.reducedArcsProg`: the program.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.boundArcsProg`: the loops with the bounds, which come
  before the arcs.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.reducedArcsProg_spec`: it appends the arcs that
  `STNU.Tables.recordArc` gives, with at most `9` memory operations for each record.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.boundArcsProg_spec`: the loops are written with at most
  `4 * n` memory operations.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_reducedArcsProg`,
  `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_boundArcsProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed
open Cslib.Algorithms.TemporalNetworks

/-- What a loop over edge records reads and writes. -/
structure ArcArgs where
  /-- The address of the records. -/
  recs : ℕ
  /-- The address of the potential. -/
  pot : ℕ
  /-- The address of the marks. -/
  mark : ℕ
  /-- The mark that an edge must end in. -/
  want : ℕ
  /-- The number that an edge must not start from. -/
  source : ℕ
  /-- Whether arcs are reversed: `0` if not. -/
  rev : ℕ
  /-- The increase of the first number of an arc. -/
  shift : ℕ
  /-- The address of the output. -/
  out : ℕ

/-- The eight words of `ArcArgs`. -/
word_enc_structure arcArgsWords : ArcArgs where
  recs : wordWords,
  pot : wordWords,
  mark : wordWords,
  want : wordWords,
  source : wordWords,
  rev : wordWords,
  shift : wordWords,
  out : wordWords

instance : WordEncoding ArcArgs := ⟨8, arcArgsWords⟩

private def reducedArcBody (x : (ArcArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((⟨recs, pot, mark, want, source, rev, shift, out⟩, i), acc) := x
  let p ← Memory.read (recs + 3 * i)
  if p = source then pure acc else
  let c ← Memory.read (recs + 3 * i + 2)
  if c = 1 then pure acc else
  let q ← Memory.read (recs + 3 * i + 1)
  let f ← Memory.read (mark + q)
  if f ≠ want then pure acc else
  let hp ← Memory.read (pot + p)
  let hq ← Memory.read (pot + q)
  let a ← signedAddProg (hp, c)
  let r ← signedSubProg (a, hq)
  Memory.write (out + 3 * acc) ((if rev = 0 then p else q) + shift)
  Memory.write (out + 3 * acc + 1) (if rev = 0 then q else p)
  Memory.write (out + 3 * acc + 2) (r / 2)
  pure (acc + 1)

private def reducedArcSafe (w : ℕ) (x : (ArcArgs × ℕ) × ℕ) (s : Memory.State) :
    Prop :=
  let ((⟨recs, pot, mark, _, _, _, shift, out⟩, i), acc) := x
  let p := s.mem (recs + 3 * i)
  let q := s.mem (recs + 3 * i + 1)
  recs + 3 * i + 2 < s.frontier ∧ pot + p < s.frontier ∧ pot + q < s.frontier ∧
    mark + q < s.frontier ∧ Fits w 3 ∧ Fits w (p + shift) ∧ Fits w (q + shift) ∧
    Fits w (out + 3 * acc + 3) ∧
    Fits w (s.mem (pot + p) + s.mem (recs + 3 * i + 2) + s.mem (pot + q) + 4)

private theorem realizes_reducedArcBody :
    Realizes .exact reducedArcBody WordEncoding.encode WordEncoding.encode reducedArcSafe
      (fun _ _ => 0) := by
  unfold reducedArcBody
  realize [signedAddProg_realizes, signedSubProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨recs, pot, mark, want, source, rev, shift, out⟩, i⟩, acc⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₈, h₉, h₆, h₇⟩ := h
    have hfr := hmem.frontier_fits
    have hadd := clientResult_signedAddProg_le s (s.mem (pot + s.mem (recs + 3 * i)))
      (s.mem (recs + 3 * i + 2))
    try dsimp only
    first | omega | exact hfr.of_le (by omega) |
      exact h₆.of_le (by omega) | exact h₇.of_le (by omega)

/-- The three words of an edge record. -/
@[expose] def recordWords {n : ℕ} : Fin n × Fin n × WithTop ℤ → Fin 3 → ℕ
  | (p, q, w) => ![p, q, Signed.encodeDist w]

/-- The three words of an arc `(u, v, w)` with its reduced length for the potential `h`. The number
of `u` is increased by `shift`, so that the arcs of one vertex can be given to another. -/
@[expose] def reducedWords {n : ℕ} (shift : ℕ) (h : Fin n → ℤ) : Fin n × Fin n × ℤ → Fin 3 → ℕ
  | (u, v, w) => ![u + shift, v, (h v + w - h u).toNat]

private theorem reducedArcBody_spec {w n recs potBase markBase want source shift out i acc : ℕ}
    {rev : Bool} {p q : Fin n} {c : WithTop ℤ} {pot : Fin n → ℤ} {mark : Fin n → Bool}
    {t : Memory.State}
    (hp : t.mem (recs + 3 * i) = p)
    (hq : t.mem (recs + 3 * i + 1) = q) (hc : t.mem (recs + 3 * i + 2) = Signed.encodeDist c)
    (hpot : ∀ p : Fin n, t.mem (potBase + p) = Signed.encode (pot p))
    (hmark : t.mem (markBase + q) = want ↔ mark q = false)
    (hrecs : recs + 3 * i + 2 < t.frontier) (hpotf : potBase + n ≤ t.frontier)
    (hmarkf : markBase + n ≤ t.frontier) (hacc : out + 3 * acc ≤ t.frontier)
    (hfit : Fits w (t.frontier + 3)) (hshift : Fits w (n + shift))
    (hsmall : Fits w (Signed.encode (pot p) + Signed.encodeDist c + Signed.encode (pot q) + 4))
    (hreduced : ∀ d : ℤ, c = d → mark q = false → p.val ≠ source → 0 ≤ pot p + d - pot q) :
    let new := (STNU.Tables.recordArc rev mark source (p, q, c)).toList.map
      (reducedWords shift fun p => if rev then pot p else -pot p)
    out + 3 * (acc + new.length) ≤ t.frontier →
    reducedArcSafe w ((⟨recs, potBase, markBase, want, source, rev.toNat, shift, out⟩, i), acc) t ∧
      Memory.FramedTriple w t
        (reducedArcBody
          ((⟨recs, potBase, markBase, want, source, rev.toNat, shift, out⟩, i), acc)) 9
        (Set.Ico (out + 3 * acc) (out + 3 * (acc + new.length))) fun acc' t' =>
          acc' = acc + new.length ∧ t'.frontier = t.frontier ∧
            HoldsRecords 3 (out + 3 * acc) new t'.mem := by
  intro new hroom
  have hpl := p.isLt
  have hql := q.isLt
  refine ⟨?_, ?_⟩
  · dsimp only [reducedArcSafe]
    rw [hp, hq, hc, hpot, hpot]
    exact ⟨hrecs, by omega, by omega, by omega, hfit.of_le (by omega),
      hshift.of_le (by omega), hshift.of_le (by omega), hfit.of_le (by omega), hsmall⟩
  dsimp only [reducedArcBody]
  by_cases h₁ : p.val = source
  · have hnew : new = [] := by simp [new, STNU.Tables.recordArc, h₁]
    rw [hnew]
    framed_triple [hp, h₁]
    exact ⟨rfl, rfl, HoldsRecords.nil _ _ _⟩
  cases c with
  | top =>
    have hnew : new = [] := by simp [new, STNU.Tables.recordArc]
    rw [hnew]
    framed_triple [hp, h₁, hc, Signed.encodeDist_top]
    exact ⟨rfl, rfl, HoldsRecords.nil _ _ _⟩
  | coe d =>
  have hc1 := Signed.encode_ne_one d
  rw [Signed.encodeDist_coe] at hc hsmall
  cases h₂ : mark q with
  | true =>
    have hf : t.mem (markBase + q) ≠ want := fun h => by simp [hmark.mp h] at h₂
    have hnew : new = [] := by simp [new, STNU.Tables.recordArc, h₂]
    rw [hnew]
    framed_triple [hp, h₁, hc, hc1, hq, hf]
    exact ⟨rfl, rfl, HoldsRecords.nil _ _ _⟩
  | false =>
  have hf : t.mem (markBase + q) = want := hmark.mpr h₂
  have hr := hreduced d rfl h₂ h₁
  have hadd := Memory.FramedTriple.of_readOnly (validHistory_signedAddProg w t _)
    (clientState_signedAddProg t _) (clientResult_signedAddProg t (pot p) d)
    (memoryCost_signedAddProg _ t).le
  have hsub := Memory.FramedTriple.of_readOnly (validHistory_signedSubProg w t _)
    (clientState_signedSubProg t _) (clientResult_signedSubProg t (pot p + d) (pot q))
    (memoryCost_signedSubProg _ t).le
  have hhalf : Signed.encode (pot p + d - pot q) / 2 = (pot p + d - pot q).toNat := by
    unfold Signed.encode
    split_ifs <;> omega
  have hrf : Fits w (pot p + d - pot q).toNat := by
    refine hsmall.of_le ?_
    unfold Signed.encode
    split_ifs <;> omega
  have hpf : Fits w p := hfit.of_le (by omega)
  have hqf : Fits w q := hfit.of_le (by omega)
  have hps : Fits w (p + shift) := hshift.of_le (by omega)
  have hqs : Fits w (q + shift) := hshift.of_le (by omega)
  cases rev with
  | true =>
    have hnew : new = [![(q : ℕ) + shift, p, (pot p + d - pot q).toNat]] := by
      simp [new, STNU.Tables.recordArc, h₂, h₁, reducedWords]
    rw [hnew, List.length_singleton] at hroom ⊢
    framed_triple [hp, h₁, hc, hc1, hq, hf, hpot, hhalf, Bool.toNat_true, one_ne_zero]
    refine ⟨rfl, rfl, HoldsRecords.singleton ?_⟩
    simp [Fin.forall_fin_succ, Function.update_apply]
  | false =>
    have hnew : new = [![(p : ℕ) + shift, q, (pot p + d - pot q).toNat]] := by
      simp [new, STNU.Tables.recordArc, h₂, h₁, reducedWords]
      omega
    rw [hnew, List.length_singleton] at hroom ⊢
    framed_triple [hp, h₁, hc, hc1, hq, hf, hpot, hhalf, Bool.toNat_false]
    refine ⟨rfl, rfl, HoldsRecords.singleton ?_⟩
    simp [Fin.forall_fin_succ, Function.update_apply]

/-- Go through `count` edge records and append their arcs, with reduced lengths, to the `acc` arcs
at `out`. The answer is the new number of arcs. -/
def reducedArcsProg : (ArcArgs × ℕ) × ℕ → Memory.Prog ℕ
  | ((x, count), acc) => forRangeFoldProg reducedArcBody x count acc

/-- What the machine code of `reducedArcsProg` needs. -/
def reducedArcsSafe (w : ℕ) : (ArcArgs × ℕ) × ℕ → Memory.State → Prop
  | ((env, count), acc), s => forRangeFoldSafe reducedArcBody reducedArcSafe w env count acc s

/-- Uniform `Realizes .exact` certificate for `reducedArcsProg`. -/
theorem realizes_reducedArcsProg :
    Realizes .exact reducedArcsProg WordEncoding.encode WordEncoding.encode reducedArcsSafe
      (fun _ _ => 0) :=
  realizes_forRangeFoldProg realizes_reducedArcBody fun ⟨⟨⟨_, _, _, _, _, _, _, _⟩, _⟩, _⟩ _ => by
    rw [reducedArcBody, memoryCost_bind']; exact Nat.le_add_right 1 _

/-- **The arcs of a search in memory.** The search on reversed arcs uses the potential, and the one
along the edges uses its negation. -/
theorem reducedArcsProg_spec {w n recs potBase markBase want source shift out : ℕ}
    {rev : Bool} {R : List (Fin n × Fin n × WithTop ℤ)} {pot : Fin n → ℤ} {mark : Fin n → Bool}
    {rows : List (Fin 3 → ℕ)} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hrecs : HoldsRecords 3 recs (R.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potBase + p) = Signed.encode (pot p))
    (hmark : ∀ q : Fin n, s.mem (markBase + q) = want ↔ mark q = false)
    (hrows : HoldsRecords 3 out rows s.mem) (hrecs_out : recs + 3 * R.length ≤ out)
    (hpot_out : potBase + n ≤ out) (hmark_out : markBase + n ≤ out)
    (hout : out + 3 * (rows.length + R.length) ≤ s.frontier) (hfit : Fits w (s.frontier + 3))
    (hshift : Fits w (n + shift))
    (hsmall : ∀ p q c, (p, q, c) ∈ R →
      Fits w (Signed.encode (pot p) + Signed.encodeDist c + Signed.encode (pot q) + 4))
    (hreduced : ∀ p q (c : ℤ), (p, q, (c : WithTop ℤ)) ∈ R → mark q = false → p.val ≠ source →
      0 ≤ pot p + c - pot q) :
    let all := rows ++ (R.filterMap (STNU.Tables.recordArc rev mark source)).map
      (reducedWords shift fun p => if rev then pot p else -pot p)
    let x : (ArcArgs × ℕ) × ℕ :=
      ((⟨recs, potBase, markBase, want, source, rev.toNat, shift, out⟩, R.length), rows.length)
    reducedArcsSafe w x s ∧
      Memory.FramedTriple w s (reducedArcsProg x) (9 * R.length)
        (Set.Ico (out + 3 * rows.length) (out + 3 * all.length)) fun acc t =>
          acc = all.length ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
            HoldsRecords 3 out all t.mem := by
  let new (r : Fin n × Fin n × WithTop ℤ) : List (Fin 3 → ℕ) :=
    (STNU.Tables.recordArc rev mark source r).toList.map
      (reducedWords shift fun p => if rev then pot p else -pot p)
  let f (k : ℕ) : List (Fin 3 → ℕ) := R[k]?.toList.flatMap new
  have hlen (r) : (new r).length ≤ 1 := by
    simp only [new, List.length_map]
    cases STNU.Tables.recordArc rev mark source r <;> simp
  have hall : rows ++ (List.range R.length).flatMap f =
      rows ++ (R.filterMap (STNU.Tables.recordArc rev mark source)).map
        (reducedWords shift fun p => if rev then pot p else -pot p) := by
    have hget (l : List (Fin n × Fin n × WithTop ℤ)) :
        (List.range l.length).flatMap (fun k => l[k]?.toList) = l := by
      induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton l a ih =>
        rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append]
        conv_rhs => rw [← ih]
        congr 1
        · exact List.flatMap_congr fun k hk => by
            rw [List.getElem?_append_left (List.mem_range.mp hk)]
        · simp
    rw [List.filterMap_eq_flatMap_toList, List.map_flatMap, ← List.flatMap_assoc, hget]
  have hcount : (rows ++ (List.range R.length).flatMap f).length ≤ rows.length + R.length := by
    rw [hall, List.length_append, List.length_map]
    exact Nat.add_le_add_left (List.length_filterMap_le _ _) _
  intro all x
  have h := forRangeFoldProg_append (body := reducedArcBody) (bodySafe := reducedArcSafe) (c := 9)
    (env := ⟨recs, potBase, markBase, want, source, rev.toNat, shift, out⟩) (n := R.length) (f := f)
    hwf hrows (by omega) fun k hk t hfr hwt => by
      intro acc hmod hle
      have hacc : out + 3 * rows.length ≤ out + 3 * acc := by
        simp only [acc, List.length_append]
        omega
      have hsame (a : ℕ) (ha : a < out) : t.mem a = s.mem a :=
        hmod.2 a (by omega) fun h => absurd h.1 (by omega)
      have hr (j : Fin 3) : t.mem (recs + 3 * k + j) = recordWords R[k] j := by
        rw [hsame _ (by omega), hrecs k (by simpa using hk) j, List.getElem_map]
      have hf : f k = new R[k] := by simp [f, hk]
      have hmem : R[k] ∈ R := List.getElem_mem hk
      rw [hf] at hle ⊢
      generalize R[k] = r at hr hmem hle ⊢
      obtain ⟨p, q, c⟩ := r
      have hpl := p.isLt
      have hql := q.isLt
      exact reducedArcBody_spec (hr 0) (hr 1) (hr 2)
        (fun p => (hsame _ (by omega)).trans (hpot p)) (by rw [hsame _ (by omega)]; exact hmark q)
        (by omega) (by omega) (by omega) (by omega) (hfr ▸ hfit) hshift (hsmall p q c hmem)
        (fun d hd => hreduced p q d (hd ▸ hmem)) (by dsimp only [new] at hle; omega)
  rw [hall] at h
  exact h

/-! ### The bounds -/

/-- What the loop over the bounds reads and writes. -/
structure BoundArgs where
  /-- The address of the potential. -/
  pot : ℕ
  /-- Whether the potential is added: `0` if not. -/
  rev : ℕ
  /-- The code of the number to add. -/
  e : ℕ
  /-- The address of the output. -/
  out : ℕ

/-- The four words of `BoundArgs`. -/
word_enc_structure boundArgsWords : BoundArgs where
  pot : wordWords,
  rev : wordWords,
  e : wordWords,
  out : wordWords

instance : WordEncoding BoundArgs := ⟨4, boundArgsWords⟩

private def boundArcBody (x : (BoundArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((⟨pot, rev, e, out⟩, q), acc) := x
  let h ← Memory.read (pot + q)
  let a ← signedAddProg (h, e)
  Memory.write (out + 3 * acc) q
  Memory.write (out + 3 * acc + 1) q
  let b := if rev = 0 then e else a
  Memory.write (out + 3 * acc + 2) (if b % 2 = 1 then 0 else b / 2)
  pure (acc + 1)

private def boundArcSafe (w : ℕ) (x : (BoundArgs × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((⟨pot, _, e, out⟩, q), acc) := x
  pot + q < s.frontier ∧ Fits w 3 ∧ Fits w (out + 3 * acc + 3) ∧ Fits w (s.mem (pot + q) + e + 2)

private theorem realizes_boundArcBody :
    Realizes .exact boundArcBody WordEncoding.encode WordEncoding.encode boundArcSafe
      (fun _ _ => 0) := by
  unfold boundArcBody
  realize [signedAddProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨pot, rev, e, out⟩, q⟩, acc⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hfr := hmem.frontier_fits
    try dsimp only
    first | omega | exact hfr.of_le (by omega) | exact h₂.of_le (by omega) |
      exact h₃.of_le (by omega) | exact h₄.of_le (by omega)

/-- Write a loop for each of `count` vertices, with the sum of `e` and, if `rev ≠ 0`, the potential,
or `0` if the sum is negative. -/
def boundArcsProg : BoundArgs × ℕ → Memory.Prog ℕ
  | (env, count) => forRangeFoldProg boundArcBody env count 0

/-- What the machine code of `boundArcsProg` needs. -/
def boundArcsSafe (w : ℕ) : BoundArgs × ℕ → Memory.State → Prop
  | (env, count), s => forRangeFoldSafe boundArcBody boundArcSafe w env count 0 s

/-- Uniform `Realizes .exact` certificate for `boundArcsProg`. -/
theorem realizes_boundArcsProg :
    Realizes .exact boundArcsProg WordEncoding.encode WordEncoding.encode boundArcsSafe
      (fun _ _ => 0) := by
  have h := realizes_forRangeFoldProg realizes_boundArcBody fun ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ _ => by
    rw [boundArcBody, memoryCost_bind']; exact Nat.le_add_right 1 _
  unfold boundArcsProg
  realize [h]
  exact h

/-- **The bounds in memory.** -/
theorem boundArcsProg_spec {w n potBase out : ℕ} {rev : Bool} {pot : Fin n → ℤ} {e : ℤ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hpot : ∀ p : Fin n, s.mem (potBase + p) = Signed.encode (pot p)) (hpot_out : potBase + n ≤ out)
    (hout : out + 3 * n ≤ s.frontier) (hfit : Fits w (s.frontier + 3))
    (hsmall : ∀ p, Fits w (Signed.encode (pot p) + Signed.encode e + 2)) :
    let all := (List.finRange n).map fun q : Fin n =>
      (![(q : ℕ), q, ((if rev then pot q else 0) + e).toNat] : Fin 3 → ℕ)
    let x : BoundArgs × ℕ := (⟨potBase, rev.toNat, Signed.encode e, out⟩, n)
    boundArcsSafe w x s ∧
      Memory.FramedTriple w s (boundArcsProg x) (4 * n) (Set.Ico out (out + 3 * n)) fun acc t =>
        acc = n ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
          HoldsRecords 3 out all t.mem := by
  let word (q : ℕ) : Fin 3 → ℕ :=
    ![q, q, ((if h : q < n then if rev then pot ⟨q, h⟩ else 0 else 0) + e).toNat]
  have hall (k : ℕ) : (List.range k).flatMap (fun q => [word q]) = (List.range k).map word :=
    List.flatMap_pure_eq_map _ _
  have hmap : (List.range n).map word = (List.finRange n).map fun q : Fin n =>
      (![(q : ℕ), q, ((if rev then pot q else 0) + e).toNat] : Fin 3 → ℕ) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun q _ => by simp [word]
  intro all x
  have h := forRangeFoldProg_append (body := boundArcBody) (bodySafe := boundArcSafe) (c := 4)
    (env := ⟨potBase, rev.toNat, Signed.encode e, out⟩) (n := n) (f := fun q => [word q])
    (rows := []) hwf (HoldsRecords.nil 3 out s.mem) (by simpa [hall] using hout)
    fun k hk t hfr hwt => by
      have hlen : ([] ++ (List.range k).flatMap fun q => [word q]).length = k := by simp [hall]
      have hlenn : ([] ++ (List.range n).flatMap fun q => [word q]).length = n := by simp [hall]
      simp only [hlen, hlenn, List.length_singleton, List.length_nil]
      intro hmod _
      have hp : t.mem (potBase + k) = Signed.encode (pot ⟨k, hk⟩) :=
        (hmod.2 _ (by omega) fun h => absurd h.1 (by omega)).trans (hpot ⟨k, hk⟩)
      have hs := hsmall ⟨k, hk⟩
      refine ⟨?_, ?_⟩
      · dsimp only [boundArcSafe]
        rw [hp]
        exact ⟨by omega, hfit.of_le (by omega), hfit.of_le (by omega), hs⟩
      have hadd := Memory.FramedTriple.of_readOnly (validHistory_signedAddProg w t _)
        (clientState_signedAddProg t _) (clientResult_signedAddProg t (pot ⟨k, hk⟩) e)
        (memoryCost_signedAddProg _ t).le
      have hval (z : ℤ) : (if Signed.encode z % 2 = 1 then 0 else Signed.encode z / 2) =
          z.toNat := by
        unfold Signed.encode
        split_ifs <;> omega
      have hkf : Fits w k := hfit.of_le (by omega)
      have hzf (z : ℤ) (hz : z = e ∨ z = pot ⟨k, hk⟩ + e) : Fits w z.toNat := by
        refine hs.of_le ?_
        unfold Signed.encode
        rcases hz with rfl | rfl <;> split_ifs <;> omega
      dsimp only [boundArcBody]
      cases rev with
      | true =>
        have := hzf _ (.inr rfl)
        framed_triple [hp, Bool.toNat_true, one_ne_zero, hval]
        refine ⟨rfl, rfl, HoldsRecords.singleton ?_⟩
        simp [word, hk, Fin.forall_fin_succ, Function.update_apply]
      | false =>
        have := hzf _ (.inl rfl)
        framed_triple [hp, Bool.toNat_false, hval]
        refine ⟨rfl, rfl, HoldsRecords.singleton ?_⟩
        simp [word, Fin.forall_fin_succ, Function.update_apply]
  simp only [hall, List.nil_append, List.length_map, List.length_nil, Nat.mul_zero,
    Nat.add_zero, hmap, List.length_finRange] at h
  exact h

end Cslib.Algorithms.WordRAM.TemporalNetworks
