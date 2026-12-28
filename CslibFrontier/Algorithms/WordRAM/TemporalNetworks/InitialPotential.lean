/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.InPlace
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ReducedArcs
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Signed
import CslibFrontier.Tactic.Realize

/-!
# Passes over the arcs in memory

`potentialProg` runs `n` passes of the Bellman–Ford algorithm (`InPlace.relaxPass`) over two lists
of arcs in memory, and then tests whether the values are a potential.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.potentialProg_spec`: the values, the answer and the
  number of memory operations.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_potentialProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed
open Cslib.Algorithms.ShortestPaths

variable {n : ℕ}

/-- The three words of an arc. -/
@[expose] def arcWords : Fin n × Fin n × ℤ → Fin 3 → ℕ
  | (p, q, c) => recordWords (p, q, (c : ℤ))

/-! ### A pass -/

private def relaxBody (x : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((recs, pot), i) := x
  let p ← Memory.read (recs + 3 * i)
  let q ← Memory.read (recs + 3 * i + 1)
  let c ← Memory.read (recs + 3 * i + 2)
  let hp ← Memory.read (pot + p)
  let hq ← Memory.read (pot + q)
  let v ← signedAddProg (hp, c)
  if SignedLtWord v hq then Memory.write (pot + q) v else pure ()

/-- What a step of either program needs: the three words and two values are there, and the sum of a
value and a length fits a word. -/
private def arcSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((recs, pot), i) := x
  recs + 3 * i + 2 < s.frontier ∧ pot + s.mem (recs + 3 * i) < s.frontier ∧
    pot + s.mem (recs + 3 * i + 1) < s.frontier ∧
    Fits w (s.mem (pot + s.mem (recs + 3 * i)) + s.mem (recs + 3 * i + 2) + 2)

private theorem realizes_relaxBody :
    Realizes .exact relaxBody WordEncoding.encode (WordEncoding.encode (α := Unit)) arcSafe
      (fun _ _ => 0) := by
  unfold relaxBody
  realize [signedAddProg_realizes]
  all_goals
    rcases d with ⟨⟨recs, pot⟩, i⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hfr := hmem.frontier_fits
    try dsimp only at *
    first | omega | exact hfr.of_le (by omega) | exact h₄.of_le (by omega)

/-- One pass over `count` arcs. The numbers are the address of the arcs, that of the values, and the
number of arcs. -/
private def relaxProg : (ℕ × ℕ) × ℕ → Memory.Prog Unit
  | (env, count) => forRangeProg relaxBody env count

/-- What the machine code of `relaxProg` needs. -/
private def relaxSafe (w : ℕ) : (ℕ × ℕ) × ℕ → Memory.State → Prop
  | (env, count), s => forRangeSafe relaxBody arcSafe w env count s

/-- Uniform `Realizes .exact` certificate for `relaxProg`. -/
private theorem realizes_relaxProg :
    Realizes .exact relaxProg WordEncoding.encode (WordEncoding.encode (α := Unit)) relaxSafe
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_relaxBody fun ⟨⟨_, _⟩, _⟩ t => by
    rw [relaxBody, memoryCost_bind']; exact Nat.le_add_right 1 _

private theorem arc_facts {w recs pot k V W : ℕ} {A : List (Fin n × Fin n × ℤ)} {h : Fin n → ℤ}
    {t : Memory.State} (hrecs : HoldsRecords 3 recs (A.map arcWords) t.mem) (hk : k < A.length)
    (hpot : ∀ p : Fin n, t.mem (pot + p) = Signed.encode (h p))
    (hrecsf : recs + 3 * A.length ≤ t.frontier) (hpotf : pot + n ≤ t.frontier)
    (hV : ∀ p, (h p).natAbs ≤ V) (hW : ∀ {p q c}, (p, q, c) ∈ A → c.natAbs ≤ W)
    (hw : Fits w (2 * V + 2 * W + 4)) :
    t.mem (recs + 3 * k) = A[k].1 ∧ t.mem (recs + 3 * k + 1) = A[k].2.1 ∧
      t.mem (recs + 3 * k + 2) = Signed.encode A[k].2.2 ∧ arcSafe w ((recs, pot), k) t := by
  have hr (j : Fin 3) : t.mem (recs + 3 * k + j) = arcWords A[k] j := by
    rw [hrecs k (by simpa using hk) j, List.getElem_map]
  have h₀ : t.mem (recs + 3 * k) = A[k].1 := hr 0
  have h₁ : t.mem (recs + 3 * k + 1) = A[k].2.1 := hr 1
  have h₂ : t.mem (recs + 3 * k + 2) = Signed.encode A[k].2.2 := hr 2
  have b₁ := Signed.encode_le_two_mul_add_one (hV A[k].1)
  have hWk : A[k].2.2.natAbs ≤ W := hW (List.getElem_mem hk)
  have b₂ := Signed.encode_le_two_mul_add_one hWk
  have := A[k].1.isLt
  have := A[k].2.1.isLt
  refine ⟨h₀, h₁, h₂, by omega, by rw [h₀]; omega, by rw [h₁]; omega, ?_⟩
  rw [h₀, h₂, hpot]
  exact hw.of_le (by omega)

/-- **A pass.** The values become those of `InPlace.relaxPass`. -/
private theorem relaxProg_spec {w recs pot V W : ℕ} {A : List (Fin n × Fin n × ℤ)} {h : Fin n → ℤ}
    {s : Memory.State} (hrecs : HoldsRecords 3 recs (A.map arcWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (pot + p) = Signed.encode (h p))
    (hrecsf : recs + 3 * A.length ≤ s.frontier) (hpotf : pot + n ≤ s.frontier)
    (hdisj : recs + 3 * A.length ≤ pot ∨ pot + n ≤ recs)
    (hV : ∀ k p, (InPlace.relaxPass (A.take k) h p).natAbs ≤ V)
    (hW : ∀ {p q c}, (p, q, c) ∈ A → c.natAbs ≤ W)
    (hw : Fits w (2 * V + 2 * W + 4)) :
    relaxSafe w ((recs, pot), A.length) s ∧
      Memory.FramedTriple w s (relaxProg ((recs, pot), A.length)) (6 * A.length)
        (Set.Ico pot (pot + n)) fun _ t => t.frontier = s.frontier ∧
          ∀ p : Fin n, t.mem (pot + p) = Signed.encode (InPlace.relaxPass A h p) := by
  refine forRangeProg_framed (fun k t => t.frontier = s.frontier ∧
      ∀ p : Fin n, t.mem (pot + p) = Signed.encode (InPlace.relaxPass (A.take k) h p))
    ⟨rfl, by simpa [InPlace.relaxPass] using hpot⟩ (fun k hk t ⟨hf, hp⟩ hmod => ?_)
    fun t ⟨hf, hp⟩ _ => ⟨hf, by simpa using hp⟩
  have hrecs' : HoldsRecords 3 recs (A.map arcWords) t.mem := hrecs.congr fun x hx hx' => by
    rw [List.length_map] at hx'
    exact hmod.2 x (by omega) (by rw [Set.mem_Ico]; omega)
  obtain ⟨h₀, h₁, h₂, hsafe⟩ := arc_facts hrecs' hk hp (by omega) (by omega) (hV k) hW hw
  refine ⟨hsafe, ?_⟩
  have hnext : InPlace.relaxPass (A.take (k + 1)) h =
      InPlace.relaxArc (InPlace.relaxPass (A.take k) h) A[k] := by
    rw [List.take_succ_eq_append_getElem hk]
    simp only [InPlace.relaxPass, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hnext]
  have hV' := hV k
  generalize InPlace.relaxPass (A.take k) h = g at hp hV' ⊢
  have hWk : A[k].2.2.natAbs ≤ W := hW (List.getElem_mem hk)
  generalize A[k] = a at h₀ h₁ h₂ hWk ⊢
  obtain ⟨p, q, c⟩ := a
  dsimp only at h₀ h₁ h₂ hWk
  have hpl := p.isLt
  have hql := q.isLt
  have hadd := Memory.FramedTriple.of_readOnly (validHistory_signedAddProg w t _)
    (clientState_signedAddProg t _) (clientResult_signedAddProg t (g p) c)
    (memoryCost_signedAddProg _ t).le
  have b := Signed.encode_le_two_mul_add_one (show (g p + c).natAbs ≤ V + W by
    have := hV' p; omega)
  unfold relaxBody
  refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega) ?_))
  rw [h₀, h₁, h₂]
  refine .read_bind (by omega) (.read_bind (by omega) ?_)
  rw [hp, hp]
  refine Memory.FramedTriple.mono (c := 0 + 1) (.bind_same
    ((hadd.frame_mono (Set.empty_subset _)).mono le_rfl fun v u ⟨hv, hu⟩ => ?_)) le_rfl
    fun _ _ => id
  subst hv hu
  by_cases hlt : g p + c < g q
  · rw [ite_eq_left ((signedLtWord_iff _ _).mpr hlt)]
    refine .write (by omega) (hw.of_le (by omega)) (by rw [Set.mem_Ico]; omega) ⟨hf, fun x => ?_⟩
    dsimp only [InPlace.relaxArc]
    by_cases hx : x = q
    · subst hx
      rw [Function.update_self, Function.update_self, min_eq_right hlt.le]
    · have : (x : ℕ) ≠ q := Fin.val_ne_of_ne hx
      rw [Function.update_of_ne (by omega), Function.update_of_ne hx, hp]
  · rw [ite_eq_right ((signedLtWord_iff _ _).not.mpr hlt)]
    refine .pure ⟨hf, fun x => ?_⟩
    dsimp only [InPlace.relaxArc]
    rw [min_eq_left (not_lt.mp hlt), Function.update_eq_self, hp]

/-! ### The test -/

private def isPotentialBody (x : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((recs, pot), i), acc) := x
  let p ← Memory.read (recs + 3 * i)
  let q ← Memory.read (recs + 3 * i + 1)
  let c ← Memory.read (recs + 3 * i + 2)
  let hp ← Memory.read (pot + p)
  let hq ← Memory.read (pot + q)
  let v ← signedAddProg (hp, c)
  if SignedLtWord v hq then pure 0 else pure acc

private theorem realizes_isPotentialBody :
    Realizes .exact isPotentialBody WordEncoding.encode WordEncoding.encode
      (fun w x s => arcSafe w x.1 s) (fun _ _ => 0) := by
  unfold isPotentialBody
  realize [signedAddProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨recs, pot⟩, i⟩, acc⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hfr := hmem.frontier_fits
    try dsimp only at *
    first | omega | exact hfr.of_le (by omega) | exact h₄.of_le (by omega)

/-- The answer is `acc` if the values are a potential of `count` arcs, and `0` if not. -/
private def isPotentialProg : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, count), acc) => forRangeFoldProg isPotentialBody env count acc

/-- What the machine code of `isPotentialProg` needs. -/
private def isPotentialSafe (w : ℕ) : ((ℕ × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | ((env, count), acc), s =>
    forRangeFoldSafe isPotentialBody (fun w x s => arcSafe w x.1 s) w env count acc s

/-- Uniform `Realizes .exact` certificate for `isPotentialProg`. -/
private theorem realizes_isPotentialProg :
    Realizes .exact isPotentialProg WordEncoding.encode WordEncoding.encode isPotentialSafe
      (fun _ _ => 0) :=
  realizes_forRangeFoldProg realizes_isPotentialBody fun ⟨⟨⟨_, _⟩, _⟩, _⟩ _ => by
    rw [isPotentialBody, memoryCost_bind']; exact Nat.le_add_right 1 _

open Classical in
/-- **The test.** -/
private theorem isPotentialProg_spec {w recs pot V W acc : ℕ} {A : List (Fin n × Fin n × ℤ)}
    {h : Fin n → ℤ} {s : Memory.State} (hrecs : HoldsRecords 3 recs (A.map arcWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (pot + p) = Signed.encode (h p))
    (hrecsf : recs + 3 * A.length ≤ s.frontier) (hpotf : pot + n ≤ s.frontier)
    (hV : ∀ p, (h p).natAbs ≤ V) (hW : ∀ {p q c}, (p, q, c) ∈ A → c.natAbs ≤ W)
    (hw : Fits w (2 * V + 2 * W + 4)) :
    isPotentialSafe w (((recs, pot), A.length), acc) s ∧
      Memory.FramedTriple w s (isPotentialProg (((recs, pot), A.length), acc)) (5 * A.length) ∅
        fun r t => r = (if InPlace.IsPotential A h then acc else 0) ∧ t = s := by
  refine forRangeFoldProg_framed (fun k r t => t = s ∧
      r = if InPlace.IsPotential (A.take k) h then acc else 0)
    ⟨rfl, by simp [InPlace.IsPotential, ShortestPaths.ArcGraph.IsFeasiblePotential]⟩
    (fun k hk r t ⟨ht, hr⟩ _ => ?_)
    fun r t ⟨ht, hr⟩ _ => ⟨by simpa using hr, ht⟩
  subst ht hr
  obtain ⟨h₀, h₁, h₂, hsafe⟩ := arc_facts hrecs hk hpot hrecsf hpotf hV hW hw
  refine ⟨hsafe, ?_⟩
  have hnext : InPlace.IsPotential (A.take (k + 1)) h ↔
      InPlace.IsPotential (A.take k) h ∧ h A[k].2.1 ≤ h A[k].1 + A[k].2.2 := by
    rw [List.take_succ_eq_append_getElem hk]
    exact InPlace.isPotential_append.trans (and_congr_right fun _ => InPlace.isPotential_singleton)
  have hpl := A[k].1.isLt
  have hql := A[k].2.1.isLt
  have hadd := Memory.FramedTriple.of_readOnly (validHistory_signedAddProg w t _)
    (clientState_signedAddProg t _) (clientResult_signedAddProg t (h A[k].1) A[k].2.2)
    (memoryCost_signedAddProg _ t).le
  unfold isPotentialBody
  refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega) ?_))
  rw [h₀, h₁, h₂]
  refine .read_bind (by omega) (.read_bind (by omega) ?_)
  rw [hpot, hpot]
  refine Memory.FramedTriple.mono (c := 0 + 0) (.bind_same
    (hadd.mono le_rfl fun v u ⟨hv, hu⟩ => ?_)) le_rfl fun _ _ => id
  subst hv hu
  by_cases hlt : h A[k].1 + A[k].2.2 < h A[k].2.1
  · rw [ite_eq_left ((signedLtWord_iff _ _).mpr hlt)]
    exact .pure ⟨rfl, by rw [ite_eq_right (fun hc => (hnext.mp hc).2.not_gt hlt)]⟩
  · rw [ite_eq_right ((signedLtWord_iff _ _).not.mpr hlt)]
    refine .pure ⟨rfl, ?_⟩
    simp only [hnext, not_lt.mp hlt, and_true]

/-! ### All passes -/

/-- What the passes for the first potential read and write. -/
structure PotentialArgs where
  /-- The address of the ordinary arcs. -/
  recs : ℕ
  /-- The number of ordinary arcs. -/
  count : ℕ
  /-- The address of the lower-case arcs. -/
  lowers : ℕ
  /-- The number of lower-case arcs. -/
  links : ℕ
  /-- The address of the values. -/
  pot : ℕ

/-- The five words of `PotentialArgs`. -/
word_enc_structure potentialArgsWords : PotentialArgs where
  recs : wordWords,
  count : wordWords,
  lowers : wordWords,
  links : wordWords,
  pot : wordWords

instance : WordEncoding PotentialArgs := ⟨5, potentialArgsWords⟩

private def passBody (x : PotentialArgs × ℕ) : Memory.Prog Unit := do
  let (⟨recs, M, lowers, m, pot⟩, _) := x
  -- This read lets every pass cost something, even if there are no arcs.
  let _ ← Memory.read pot
  relaxProg ((recs, pot), M)
  relaxProg ((lowers, pot), m)

private def passSafe (w : ℕ) (x : PotentialArgs × ℕ) (s : Memory.State) : Prop :=
  let (⟨recs, M, lowers, m, pot⟩, _) := x
  relaxSafe w ((recs, pot), M) s ∧
    relaxSafe w ((lowers, pot), m) ((Memory.spec 0).clientState s (relaxProg ((recs, pot), M)))

private theorem realizes_passBody :
    Realizes .exact passBody WordEncoding.encode (WordEncoding.encode (α := Unit)) passSafe
      (fun _ _ => 0) := by
  unfold passBody
  realize [realizes_relaxProg]
  all_goals first | exact h.1 | exact h.2

/-- Find a potential of two lists of arcs in `n` passes, and test it. The answer is `1` if the
values are a potential, and `0` if not. -/
def potentialProg : PotentialArgs × ℕ → Memory.Prog ℕ
  | (⟨recs, M, lowers, m, pot⟩, n) => do
    forRangeProg passBody ⟨recs, M, lowers, m, pot⟩ n
    let b ← isPotentialProg (((recs, pot), M), 1)
    isPotentialProg (((lowers, pot), m), b)

/-- What the machine code of `potentialProg` needs. -/
def potentialSafe (w : ℕ) : PotentialArgs × ℕ → Memory.State → Prop
  | (⟨recs, M, lowers, m, pot⟩, n), s =>
    let s₁ := (Memory.spec 0).clientState s (forRangeProg passBody ⟨recs, M, lowers, m, pot⟩ n)
    let y := (((recs, pot), M), 1)
    forRangeSafe passBody passSafe w ⟨recs, M, lowers, m, pot⟩ n s ∧ Fits w 1 ∧
      isPotentialSafe w y s₁ ∧
      isPotentialSafe w (((lowers, pot), m), (Memory.spec 0).clientResult s₁ (isPotentialProg y))
        ((Memory.spec 0).clientState s₁ (isPotentialProg y))

/-- Uniform `Realizes .exact` certificate for `potentialProg`. -/
theorem realizes_potentialProg :
    Realizes .exact potentialProg WordEncoding.encode WordEncoding.encode potentialSafe
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeProg realizes_passBody fun ⟨⟨_, _, _, _, _⟩, _⟩ t => by
    rw [passBody, memoryCost_bind']; exact Nat.le_add_right 1 _
  unfold potentialProg
  realize [hloop, realizes_isPotentialProg]
  all_goals first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2

open Classical in
/-- **All passes.** Starting from `0`, the values become those after `n` passes of
`InPlace.relaxPass`, and the answer tells whether they are a potential. -/
theorem potentialProg_spec {w recs lowers pot W : ℕ} {A₁ A₂ : List (Fin n × Fin n × ℤ)}
    {s : Memory.State} (hrecs : HoldsRecords 3 recs (A₁.map arcWords) s.mem)
    (hlowers : HoldsRecords 3 lowers (A₂.map arcWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (pot + p) = 0)
    (hrecsf : recs + 3 * A₁.length ≤ pot) (hlowersf : lowers + 3 * A₂.length ≤ pot)
    (hpotf : pot + n ≤ s.frontier)
    (hW : ∀ {p q c}, (p, q, c) ∈ A₁ ++ A₂ → c.natAbs ≤ W)
    (hw : Fits w (2 * (n * (A₁.length + A₂.length) * W) + 2 * W + 4)) :
    let y : PotentialArgs × ℕ := (⟨recs, A₁.length, lowers, A₂.length, pot⟩, n)
    let h := (InPlace.relaxPass (A₁ ++ A₂))^[n] 0
    potentialSafe w y s ∧
      Memory.FramedTriple w s (potentialProg y)
        ((1 + 6 * A₁.length + 6 * A₂.length) * n + (5 * A₁.length + 5 * A₂.length))
        (Set.Ico pot (pot + n)) fun b t =>
          b = (if InPlace.IsPotential (A₁ ++ A₂) h then 1 else 0) ∧ t.frontier = s.frontier ∧
            ∀ p : Fin n, t.mem (pot + p) = Signed.encode (h p) := by
  intro y h
  set L := A₁.length + A₂.length with hL
  have hW₁ {p q c} (ha : (p, q, c) ∈ A₁) : c.natAbs ≤ W := hW (List.mem_append_left _ ha)
  have hW₂ {p q c} (ha : (p, q, c) ∈ A₂) : c.natAbs ≤ W := hW (List.mem_append_right _ ha)
  have hlow (A : List (Fin n × Fin n × ℤ))
      (hA : ∀ {p q c}, (p, q, c) ∈ A → c.natAbs ≤ W) {p q c} (ha : (p, q, c) ∈ A) :
      -(W : ℤ) ≤ c := by have := hA ha; omega
  -- The values stay between `-(n * L * W)` and `0`, also in the middle of a pass.
  have hV (j : ℕ) (hj : j < n) (B : List (Fin n × Fin n × ℤ)) (hB : B.length ≤ L)
      (hBW : ∀ {p q c}, (p, q, c) ∈ B → c.natAbs ≤ W) (p : Fin n) :
      (InPlace.relaxPass B ((InPlace.relaxPass (A₁ ++ A₂))^[j] 0) p).natAbs ≤ n * L * W := by
    have h₁ := InPlace.sub_le_relaxPass (hlow B hBW)
      (InPlace.neg_le_relaxPass_iterate (hlow _ hW) j) p
    have h₂ := (InPlace.relaxPass_le B _ p).trans (InPlace.relaxPass_iterate_nonpos (A₁ ++ A₂) j p)
    have h₃ : j * L * W + B.length * W ≤ n * L * W := by
      calc j * L * W + B.length * W ≤ j * L * W + L * W := by gcongr
        _ = (j + 1) * L * W := by ring
        _ ≤ n * L * W := by gcongr; omega
    rw [List.length_append, ← hL] at h₁
    push_cast at h₁
    zify at h₃ ⊢
    rw [abs_le]
    constructor <;> linarith
  have hkeep {t : Memory.State} (hmod : Memory.Modifies (Set.Ico pot (pot + n)) s t) :
      HoldsRecords 3 recs (A₁.map arcWords) t.mem ∧
        HoldsRecords 3 lowers (A₂.map arcWords) t.mem := by
    refine ⟨hrecs.congr fun x _ hx => ?_, hlowers.congr fun x _ hx => ?_⟩ <;>
    · rw [List.length_map] at hx
      exact hmod.2 x (by omega) (by rw [Set.mem_Ico]; omega)
  have hstep (k : ℕ) (hk : k < n) (t : Memory.State) (hinv : t.frontier = s.frontier ∧
      ∀ p : Fin n, t.mem (pot + p) = Signed.encode ((InPlace.relaxPass (A₁ ++ A₂))^[k] 0 p))
      (hmod : Memory.Modifies (Set.Ico pot (pot + n)) s t) :
      passSafe w (⟨recs, A₁.length, lowers, A₂.length, pot⟩, k) t ∧
        Memory.FramedTriple w t (passBody (⟨recs, A₁.length, lowers, A₂.length, pot⟩, k))
          (1 + 6 * A₁.length + 6 * A₂.length) (Set.Ico pot (pot + n)) fun _ t' =>
            t'.frontier = s.frontier ∧ ∀ p : Fin n,
              t'.mem (pot + p) = Signed.encode ((InPlace.relaxPass (A₁ ++ A₂))^[k + 1] 0 p) := by
    obtain ⟨hf, hp⟩ := hinv
    obtain ⟨hr, -⟩ := hkeep hmod
    have hV₁ (i : ℕ) := hV k hk (A₁.take i) (by rw [List.length_take]; omega)
      fun ha => hW₁ (List.mem_of_mem_take ha)
    have hV₂ (i : ℕ) (p : Fin n) : (InPlace.relaxPass (A₂.take i)
        (InPlace.relaxPass A₁ ((InPlace.relaxPass (A₁ ++ A₂))^[k] 0)) p).natAbs ≤ n * L * W := by
      have := hV k hk (A₁ ++ A₂.take i) (by rw [List.length_append, List.length_take]; omega)
        (fun ha => (List.mem_append.mp ha).elim hW₁ fun ha =>
          hW₂ (List.mem_of_mem_take ha)) p
      rwa [InPlace.relaxPass, List.foldl_append] at this
    have hnext : (InPlace.relaxPass (A₁ ++ A₂))^[k + 1] 0 =
        InPlace.relaxPass A₂ (InPlace.relaxPass A₁ ((InPlace.relaxPass (A₁ ++ A₂))^[k] 0)) := by
      rw [Function.iterate_succ_apply']
      exact List.foldl_append
    obtain ⟨hs₁, h₁⟩ := relaxProg_spec hr hp (by omega) (by omega) (.inl hrecsf) hV₁ hW₁ hw
    obtain ⟨_, u, -, hu, h₁', hm, hf₁, hp₁⟩ := h₁.exists_eq
    unfold passSafe passBody
    dsimp only
    rw [hu]
    obtain ⟨-, hl⟩ := hkeep (hmod.trans hm)
    obtain ⟨hs₂, h₂⟩ := relaxProg_spec hl hp₁ (by omega) (by omega) (.inl hlowersf) hV₂ hW₂ hw
    refine ⟨⟨hs₁, hs₂⟩, Memory.FramedTriple.mono (c := 6 * A₁.length + 6 * A₂.length + 1)
      (.read_bind (by omega) (.bind_same (h₁'.mono le_rfl fun _ v ⟨_, hv⟩ => ?_))) (by omega)
      fun _ _ => id⟩
    subst hv
    refine h₂.mono le_rfl fun _ v ⟨hf₂, hp₂⟩ => ⟨by omega, fun p => ?_⟩
    rw [hnext, hp₂]
  obtain ⟨hsafe, hloop⟩ := forRangeProg_framed (Q := fun t => t.frontier = s.frontier ∧
      ∀ p : Fin n, t.mem (pot + p) = Signed.encode (h p))
    (fun k t => t.frontier = s.frontier ∧
      ∀ p : Fin n, t.mem (pot + p) = Signed.encode ((InPlace.relaxPass (A₁ ++ A₂))^[k] 0 p))
    ⟨rfl, fun p => (hpot p).trans (Signed.encode_natCast_eq_add_self 0).symm⟩ hstep fun t ht _ => ht
  obtain ⟨_, u, -, hu, hloop', hm, hf, hp⟩ := hloop.exists_eq
  unfold potentialSafe potentialProg
  dsimp only
  rw [hu]
  obtain ⟨hr, hl⟩ := hkeep hm
  have hh (p : Fin n) : (h p).natAbs ≤ n * L * W := by
    have h₁ := InPlace.neg_le_relaxPass_iterate (hlow _ hW) n p
    have h₂ := InPlace.relaxPass_iterate_nonpos (A₁ ++ A₂) n p
    rw [List.length_append, ← hL] at h₁
    change (((InPlace.relaxPass (A₁ ++ A₂))^[n] 0) p).natAbs ≤ _
    omega
  obtain ⟨hs₁, h₁⟩ := isPotentialProg_spec (acc := 1) hr hp (by omega) (by omega) hh hW₁ hw
  obtain ⟨-, -, -, hr₁, ht₁⟩ := framedTriple_iff_realization.mp h₁
  obtain ⟨hs₂, h₂⟩ := isPotentialProg_spec (acc := if InPlace.IsPotential A₁ h then 1 else 0) hl hp
    (by omega) (by omega) hh hW₂ hw
  rw [hr₁, ht₁]
  refine ⟨⟨hsafe, hw.of_le (by omega), hs₁, hs₂⟩, ?_⟩
  refine .bind_same (hloop'.mono le_rfl fun _ v ⟨_, hv⟩ => ?_)
  subst hv
  refine .bind_same ((h₁.frame_mono (Set.empty_subset _)).mono le_rfl fun b v ⟨hb, hv⟩ => ?_)
  subst hb hv
  refine (h₂.frame_mono (Set.empty_subset _)).mono le_rfl fun b v ⟨hb, hv⟩ => ?_
  subst hb hv
  refine ⟨?_, hf, hp⟩
  by_cases h₁ : InPlace.IsPotential A₁ h <;> by_cases h₂ : InPlace.IsPotential A₂ h <;>
    simp [InPlace.isPotential_append, h₁, h₂]

end Cslib.Algorithms.WordRAM.TemporalNetworks
