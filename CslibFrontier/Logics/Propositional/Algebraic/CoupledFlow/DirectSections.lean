/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.SwitchedIndex
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Lifting
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.RectanglePruning
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ThresholdSections
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization

/-!
# Sections of directly shared polynomial lines

## Main definitions

* `Axioms` collects bounded-degree local equations after a safe pin.
* `Section` varies an addressed entry in each free row, keeping the pins fixed.

## Main results

* `base_hard` derives base nonrefutability by extracting finite premises.
* `projects_of_proof` handles PCR with repeated imports from earlier inequalities.
* `escape` constructs the sparse expansion and the base derivation for a
  dense rectangle, then finds a pair outside the cited violations.

## References

The local exclusion rules are those of [Artsemyeu2026CoupledFlow].
-/

namespace Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Direct

open Finset MvPolynomial Cslib.BitString
noncomputable section

variable {I J K : Type} [Fintype I] [Field K] {d t b k : ℕ}
    {H : I → Finset J} {F : Set (Pattern I d)} {a : Pattern I d}
    {P : Term I b} {ρ : I → Mode} {w : I → Block b}

/-- A lifted polynomial in the indicated coefficient field. -/
public abbrev Poly (I : Type) (b : ℕ) (K : Type) [Field K] :=
  MvPolynomial (Literal (Bit I b)) K

/-- Substitution of literal truth values. -/
@[expose] public def value (f : Poly I b K) (z : Bit I b → Bool) :=
  eval (Literal.toPolyAssignment K z) f

/-- The admissible local equations on the full base cube. -/
@[expose] public def Axioms (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (K : Type) [Field K] : Set ((I → Bool) → K) :=
  evalCubeHom I K '' {g | Input H F a g ∧ g.totalDegree ≤ d}

private theorem finite_inputs {h : (I → Bool) → K}
    (mem : h ∈ PC.cubeDerivable (Axioms H F a K) d) :
    ∃ B : List (MvPolynomial I K), (∀ g ∈ B, Input H F a g ∧ g.totalDegree ≤ d) ∧
      h ∈ PC.cubeDerivable (evalCubeHom I K '' {g | g ∈ B}) d := by
  let D (B : List (MvPolynomial I K)) := PC.cubeDerivable (evalCubeHom I K '' {g | g ∈ B}) d
  let M : Submodule K ((I → Bool) → K) :=
    { carrier := {u | ∃ B, (∀ g ∈ B, Input H F a g ∧ g.totalDegree ≤ d) ∧ u ∈ D B}
      zero_mem' := ⟨[], by simp, zero_mem _⟩
      add_mem' := by
        rintro _ _ ⟨A, ha, ma⟩ ⟨B, hb, mb⟩
        refine ⟨A ++ B, List.forall_mem_append.mpr ⟨ha, hb⟩, add_mem ?_ ?_⟩
        · exact PC.cubeDerivable_mono
            (Set.image_mono (fun _ h => List.mem_append_left _ h)) le_rfl ma
        · exact PC.cubeDerivable_mono
            (Set.image_mono (fun _ h => List.mem_append_right _ h)) le_rfl mb
      smul_mem' := by
        rintro c _ ⟨B, hb, mb⟩
        exact ⟨B, hb, Submodule.smul_mem _ c mb⟩ }
  suffices PC.cubeDerivable (Axioms H F a K) d ≤ M from this mem
  apply PC.cubeDerivable_le
  · rintro _ ⟨g, hg, rfl⟩ deg
    exact ⟨[g], by simpa using hg, PC.mem_cubeDerivable_of_mem
      ⟨g, List.mem_singleton_self _, rfl⟩ deg⟩
  · rintro i p ⟨B, hb, mb⟩ deg
    exact ⟨B, hb, PC.bitVal_mul_mem_cubeDerivable mb deg⟩

/-- Simultaneous survival rules out a degree-d refutation in every field
even when all local input equations are offered at once. -/
public theorem base_hard (K : Type) [Field K] (st : Stable H F) (ha : a ∉ F) (hd : 0 < d) :
    (1 : (I → Bool) → K) ∉ PC.cubeDerivable (Axioms H F a K) d := by
  intro ref
  obtain ⟨B, hb, h⟩ := finite_inputs ref
  apply ha
  apply st
  refine Reject.pc K (B ++ Algebraic.boolAxioms I K) ?_
    ((PC.RefutableInDegree.of_one_mem_cubeDerivable
      (fun p hp => (hb p hp).2.trans (Nat.le_succ d)) h).mono (List.Subset.refl _) (by omega))
  intro p hp
  rcases List.mem_append.mp hp with g | g
  · exact (hb _ g).1
  obtain ⟨i, rfl⟩ := Algebraic.mem_boolAxioms.mp g
  exact boolean_input hd i

open scoped Classical in
private theorem local_axiom {U : Finset I} {g : (I → Bool) → K}
    (size : #a.vars + #U ≤ d) (dep : ∀ x y, (∀ i ∈ U, x i = y i) → g x = g y)
    (zero : ∀ x, Allowed H F a (a.vars ∪ U) x → g x = 0) : g ∈ Axioms H F a K := by
  classical
  have lm := mem_lowDegree_of_dependsOn (d := d) dep (by omega : #U ≤ d)
  rw [lowDegree_eq_map_restrictTotalDegree] at lm
  obtain ⟨p, hp, eq⟩ := lm
  refine ⟨p, ⟨?_, (mem_restrictTotalDegree _ _ _).mp hp⟩, eq⟩
  have ev (x) : eval (fieldBit K ∘ x) p = g x := by
    have e := congrFun (show evalCubeHom I K p = g from eq) x
    rw [evalCubeHom_apply] at e
    exact e
  exact ⟨a.vars ∪ U, (card_union_le _ _).trans (by omega),
    fun x y h => (ev _).trans ((dep _ _ fun i hi => h i (mem_union_right _ hi)).trans (ev _).symm),
    fun x hx => (ev x).trans (zero _ hx)⟩

/-- A word for every value of the logical bit. Pinned words are constant. -/
public structure Section (a : Pattern I d) (b : ℕ) where
  /-- Word assignment. -/
  word : I → Bool → Block b
  /-- Pinned blocks do not vary. -/
  fixed : ∀ i ∈ a.vars, ∀ u v, word i u = word i v
  /-- All words decode correctly when the assignment respects the pins. -/
  decode : ∀ x, matchesOn a x → bit (fun i => word i (x i)) = x

/-- The word vector corresponding to a logical assignment. -/
@[expose] public def Section.atBits (v : Section a b) (x : I → Bool) (i : I) := v.word i (x i)

/-- The path has been frozen to full words and holds on the section. -/
@[expose] public def Fixed (ρ : I → Mode) (P : Term I b) (a : Pattern I d)
    (v : Section a b) := scope P ⊆ a.vars ∧ ∀ x, Holds P (place ρ (v.atBits x))

/-- The invariant for an earlier public inequality. No safe choice of
at most 3t blocks, including the path, can force failure. -/
@[expose] public def Unforced (F : Set (Pattern I d)) (ρ : I → Mode) (t : ℕ)
    (P : Term I b) (L : Ineq (Bit I b)) :=
  ∀ c : Pattern I d, c ∉ F → #c.vars ≤ 3 * t → scope P ⊆ c.vars →
    ∀ w : I → Block b, c.bits = bit w → Holds P (place ρ w) →
      ∃ u, L.Holds (place ρ (patch c w u))

variable {v : Section a b}

omit [Fintype I] in
private theorem section_low {p : Poly I b K}
    (short : ∀ m ∈ p.support, Short ρ t m.support) (v : Section a b) :
    (fun x => value p (place ρ (v.atBits x))) ∈ lowDegree K I t :=
  low_on_pairs v.word short

/-- Derivability under every later safe section, not just the section
available when a line was first written. -/
@[expose] public def Projects (H : I → Finset J) (F : Set (Pattern I d))
    (ρ : I → Mode) (t : ℕ) (P : Term I b) (p : Poly I b K) :=
  ∀ c : Pattern I d, c ∉ F → #c.vars ≤ 4 * t →
    ∀ v : Section c b, Fixed ρ P c v →
      (fun x => value p (place ρ (v.atBits x))) ∈ PC.cubeDerivable (Axioms H F c K) d

private theorem from_row (hc : Cubic H) (size : #a.vars + t ≤ d) (hr : 3 ≤ t)
    (fr : Fixed ρ P a v) {p : Poly I b K} (short : ∀ m ∈ p.support, Short ρ t m.support)
    {j : J} (hj : (incidentAt H j).Nonempty)
    (row : ∀ z, Holds P z → value p z ≠ 0 → tally (incidentAt H j) (read z) ≠ 1)
    (room : t + 3 ≤ d) :
    (fun x => value p (place ρ (v.atBits x))) ∈ PC.cubeDerivable (Axioms H F a K) d := by
  classical
  let U := incidentAt H j
  let z (x) := place ρ (v.atBits x)
  let m (x) : K := if tally U (read (z x)) = 1 then 0 else 1
  have dep (x y) (e : ∀ i ∈ U, x i = y i) : m x = m y := by
    have eq : tally U (read (z x)) = tally U (read (z y)) := by
      unfold z tally
      rw [lookup, lookup]
      apply congrArg Finset.card
      exact filter_congr fun i hi => by simp [bit, Section.atBits, e i hi]
    simp [m, eq]
  have card : #U = 3 := hc.2.2 _ hj
  have mem : m ∈ Axioms H F a K := by
    apply local_axiom (by omega) dep
    intro x h
    have eq : read (z x) = x := (lookup _ _).trans (v.decode x h.1)
    simp [m, eq, U, h.2.1 j hj subset_union_right]
  have lm := mem_lowDegree_of_dependsOn dep card.le
  have step := PC.mul_mem_cubeDerivable (PC.mem_cubeDerivable_of_mem mem
    (lowDegree_mono (by omega : 3 ≤ d) lm)) lm (section_low short v) (by omega)
  convert step using 1
  funext x
  change value p (z x) = value p (z x) * m x
  by_cases e : value p (z x) = 0
  · simp [e]
  · have ne : tally U (read (z x)) ≠ 1 := row _ (fr.2 x) e
    simp [m, ne]

open scoped Classical in
/-- A nonzero anchored term forces failure with just the use path and
its own support fixed. Later pins do not count against this witness. -/
private theorem anchored_input
    (ht : #(scope P) ≤ t) (size : #a.vars + t ≤ d) (fr : Fixed ρ P a v)
    {L : Ineq (Bit I b)} (ok : Unforced F ρ t P L)
    {S : Finset I} (hs : #S ≤ t) {g : (I → Bool) → K}
    (dep : ∀ x y, (∀ i ∈ S, x i = y i) → g x = g y)
    (force : ∀ x, g x ≠ 0 → ∀ u : I → Block b, (∀ i ∈ S, u i = v.atBits x i) →
      ¬ L.Holds (place ρ (fun i => if i ∈ scope P then v.atBits a.bits i else u i))) :
    g ∈ Axioms H F a K := by
  apply local_axiom (by omega) dep
  intro x hx
  by_contra bad
  let U := scope P ∪ S
  have small : #U ≤ 2 * t := (card_union_le _ _).trans (by omega)
  have sub : U ⊆ a.vars ∪ S := union_subset_union fr.1 Subset.rfl
  have hu : #U ≤ d := (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
  let c : Pattern I d := ⟨U, hu, bit (v.atBits x)⟩
  have hc : c ∉ F := fun h => hx.2.2 c h sub (fun i _ => (congrFun (v.decode x hx.1) i).symm)
  obtain ⟨u, holds⟩ := ok c hc (by change #U ≤ _; omega) subset_union_left _ rfl (fr.2 x)
  have same (i) (hi : i ∈ U) : patch c (v.atBits x) u i = v.atBits x i := by
    simp [patch, show i ∈ c.vars from hi]
  apply force x bad (patch c (v.atBits x) u) (fun i hi => same i (mem_union_right _ hi))
  convert holds using 2
  funext i
  split
  · rename_i h
    rw [same _ (mem_union_left _ h)]
    exact v.fixed _ (fr.1 h) _ _
  · rfl

open scoped Classical in
private theorem from_cut
    (ht : #(scope P) ≤ t) (size : #a.vars + t ≤ d) (fr : Fixed ρ P a v)
    {L : Ineq (Bit I b)} (ok : Unforced F ρ t P L)
    {p : Poly I b K} (short : ∀ m ∈ p.support, Short ρ t m.support)
    (uses : ∀ z, Holds P z → value p z ≠ 0 → ¬ L.Holds z) :
    (fun x => value p (place ρ (v.atBits x))) ∈ PC.cubeDerivable (Axioms H F a K) d := by
  let fix (i) (u : Block b) := if i ∈ scope P then v.atBits a.bits i else u
  let z (u : I → Block b) := place ρ fun i => fix i (u i)
  let f (u) := value p (z u)
  have hf (u) : Holds P (z u) := transfer (fr.2 a.bits) (fun i hi => by simp [fix, hi])
  have low (u : I → Bool → Block b) :
      (fun x => f (fun i => u i (x i))) ∈ lowDegree K I t :=
    low_on_pairs (fun i b => fix i (u i b)) short
  obtain ⟨weight, sum⟩ := additive L ρ
  have iff' (u : I → Block b) : 1 - L.bound ≤ ∑ i, weight i (fix i (u i)) ↔ ¬ L.Holds (z u) := by
    rw [← sum (fun i => fix i (u i))]
    unfold z Ineq.Holds
    omega
  have eq (x) : z (v.atBits x) = place ρ (v.atBits x) := by
    apply congrArg (place ρ)
    funext i
    unfold fix
    split
    · exact v.fixed i (fr.1 ‹_›) _ _
    · rfl
  have res := PC.Rectangle.section_of_threshold (fun i u => weight i (fix i u)) (1 - L.bound)
    f low (fun u h => (iff' u).mpr (uses _ (hf u) h)) v.word (G := Axioms H F a K)
    (fun _ hs _ dep force => anchored_input ht size fr ok hs dep
      (fun x hx u hu => (iff' u).mp (force x hx u hu))) (d := d) (by omega)
  change (fun x => value p (z (v.atBits x))) ∈ _ at res
  simpa only [eq] using res
/-- An incoming equation uses an identity, an earlier same-field line,
a violated row or an earlier integer inequality. Re-encoding a cut only
requires the implication on the current query path. -/
@[expose] public def InputLine (H : I → Finset J) (P : Term I b)
    (earlier : Set (Poly I b K)) (cuts : Set (Ineq (Bit I b))) (p : Poly I b K) :=
  (∀ z, Holds P z → value p z = 0) ∨ p ∈ earlier ∨
    (∃ j, (incidentAt H j).Nonempty ∧ ∀ z, Holds P z → value p z ≠ 0 →
      tally (incidentAt H j) (read z) ≠ 1) ∨
    ∃ L ∈ cuts, ∀ z, Holds P z → value p z ≠ 0 → ¬ L.Holds z

/-- Each polynomial derivation preserves the invariant, including any number
of checked interpolation steps and uses of lines proved at ancestor nodes.
Temporary equations for checking an export need only vanish on this section. -/
public theorem projects_of_proof (hc : Cubic H) (hr : 3 ≤ t)
    (room : 5 * t ≤ d) (budget : (k + 1) * t ≤ d) (hp : Short ρ t P)
    {earlier : Set (Poly I b K)} {cuts : Set (Ineq (Bit I b))}
    (old : ∀ f ∈ earlier, Projects H F ρ t P f)
    (safe : ∀ L ∈ cuts, Unforced F ρ t P L)
    (ha : a ∉ F) (size : #a.vars ≤ 4 * t) (fr : Fixed ρ P a v)
    {G B ls : List (Poly I b K)} (input : ∀ f ∈ G, InputLine H P earlier cuts f ∨
      ∀ x, value f (place ρ (v.atBits x)) = 0)
    (aux : ∀ f ∈ B, ∀ z, Holds P z → value f z = 0)
    (pr : PC.RangeProof G B k ls)
    (short : ∀ g ∈ ls, ∀ m ∈ g.support, Short ρ t m.support) :
    ∀ f ∈ ls, (fun x => value f (place ρ (v.atBits x))) ∈
      PC.cubeDerivable (Axioms H F a K) d := by
  classical
  intro f hf
  let z (x) := place ρ (v.atBits x)
  let A := PC.cubeDerivable (Axioms H F a K) d
  have ht := hp _ (fr.2 a.bits)
  apply (show PC.cubeDerivable (A : Set _) d ≤ A from PC.cubeDerivable_le
    (fun _ h _ => h) (fun _ _ h h' => PC.bitVal_mul_mem_cubeDerivable h h'))
  refine pr.project (fun x => Literal.toPolyAssignment K (z x)) (by omega) budget
    (fun g hg => section_low (short g hg) v) ?_ ?_ (fun g hg x => aux g hg _ (fr.2 x)) f hf
  · exact symb_low fun x y l h => local_bit _ _ _ _ (by simp [Section.atBits, h])
  · intro g hg hl
    rcases input g hg with (eq | hold | ⟨j, hj, row⟩ | ⟨L, hL, cut⟩) | temp
    · have h : (fun x => value g (z x)) = 0 := funext fun x => eq _ (fr.2 x)
      change (fun x => value g (z x)) ∈ A
      rw [h]
      exact zero_mem _
    · exact old g hold _ ha size v fr
    · exact from_row hc (by omega) hr fr (short g hl) hj row (by omega)
    · exact from_cut ht (by omega) fr (safe _ hL) (short g hl) cut
    · change (fun x => value g (z x)) ∈ A
      rw [show (fun x => value g (z x)) = 0 from funext temp]
      exact zero_mem _

/-! ## Columns of a written line over a fixed rectangle -/

variable {n : ℕ} (e : Fin n ≃ I) (U : Finset (Fin n))

private abbrev Table (U : Finset (Fin n)) (b : ℕ) := (U × Fin (2 ^ b)) → Bool

private def fillBits (z : U → Bool) (i : I) := if h : e.symm i ∈ U then z ⟨_, h⟩ else false

open scoped Classical in
private def words (a : Pattern I d) (w : I → Block b) (x : Fin n → Fin (2 ^ b))
    (y : Table U b) (i : I) (c : Bool) : Block b :=
  if i ∈ a.vars then w i else if h : e.symm i ∈ U then
    (x (e.symm i), fun j => if j = x (e.symm i) then c else y (⟨_, h⟩, j))
  else w i

private def raw (a : Pattern I d) (w : I → Block b) (x : Fin n → Fin (2 ^ b))
    (y : Table U b) (z : U → Bool) (i : I) :=
  words e U a w x y i (fillBits e U z i)

private def addr (ρ : I → Mode) (v : U × Fin (2 ^ b)) : Bit I b :=
  .inr (e v.1, (ρ (e v.1)).1, v.2)

open scoped Classical in
private def pattern (a : Pattern I d) (ρ : I → Mode) (T : Term I b) :
    PC.SignedTerm (U × Fin (2 ^ b)) where
  support := univ.filter fun v => e v.1 ∉ a.vars ∧ ∃ c, (addr e U ρ v, c) ∈ T
  bits v := decide ((addr e U ρ v, true) ∈ T)

variable {e U} {x : Fin n → Fin (2 ^ b)} {y y' : Table U b} {z : U → Bool}
  {T : Term I b}

omit [Fintype I] in
private theorem raw_local (eq : ∀ i ∈ (pattern e U a ρ T).support, y i = y' i)
    (l : Literal (Bit I b)) (hl : l ∈ T) :
    place ρ (raw e U a w x y z) l.1 = place ρ (raw e U a w x y' z) l.1 := by
  classical
  rcases l with ⟨⟨i, u⟩ | ⟨i, c, j⟩, v⟩
  · have fst : (fun i => (raw e U a w x y z i).1) = fun i => (raw e U a w x y' z i).1 := by
      funext i
      unfold raw words
      split_ifs <;> rfl
    simp [place, fst]
  by_cases hc : c = (ρ i).1
  case neg => simp [place, right, hc]
  subst c
  by_cases hi : i ∈ a.vars
  · simp [place, right, raw, words, hi]
  by_cases hu : e.symm i ∈ U
  case neg => simp [place, right, raw, words, hu]
  have changeBit := eq (⟨e.symm i, hu⟩, j) (mem_filter.mpr ⟨mem_univ _, by
    refine ⟨by simpa using hi, v, ?_⟩
    simpa [addr] using hl⟩)
  simp [place, right, raw, words, hi, hu, changeBit]

omit [Fintype I] in
/-- A mismatching data entry must be the one overwritten cell in its
block. The owner map is therefore injective on the mismatches. -/
private theorem mismatch (hit : Holds T (place ρ (raw e U a w x y z))) :
    #{i ∈ (pattern e U a ρ T).support | y i ≠ (pattern e U a ρ T).bits i} ≤ #(scope T) := by
  classical
  let R := pattern e U a ρ T
  let M := {v ∈ R.support | y v ≠ R.bits v}
  have sub (v) (hv : v ∈ M) : e v.1 ∈ scope T ∧ v.2 = x v.1 := by
    obtain ⟨hs, ne⟩ := mem_filter.mp hv
    obtain ⟨_, hi, c, hc⟩ := mem_filter.mp hs
    refine ⟨mem_image_of_mem (fun l : Literal (Bit I b) => owner l.1) hc, ?_⟩
    have mem : (addr e U ρ v, R.bits v) ∈ T := by
      by_cases h : (addr e U ρ v, true) ∈ T
      · simp [R, pattern, h]
      · cases c <;> simp_all [R, pattern]
    have hv' : place ρ (raw e U a w x y z) (addr e U ρ v) = R.bits v := hit _ mem
    by_contra h
    apply ne
    simpa [addr, place, right, raw, words, hi, v.1.property, h] using hv'
  apply card_le_card_of_injOn (fun v => e v.1) (fun i h => (sub i h).1)
  intro v hv u hu he
  have eq : v.1 = u.1 := Subtype.ext (e.injective he)
  exact Prod.ext eq (by rw [(sub v hv).2, (sub u hu).2, eq])

private def sectionValue (e : Fin n ≃ I) (U : Finset (Fin n)) (a : Pattern I d)
    (ρ : I → Mode) (w : I → Block b) (f : Poly I b K)
    (x : Fin n → Fin (2 ^ b)) (y : Table U b) (z : U → Bool) :=
  value f (place ρ (raw e U a w x y z))

open scoped Classical in
omit [Fintype I] in
/-- Group monomials with the same table requirements. The pattern set
is chosen before both the address vector and the logical assignment. -/
private theorem expand_line (e : Fin n ≃ I) (U : Finset (Fin n)) (a : Pattern I d)
    (w : I → Block b) {p : Poly I b K}
    (short : ∀ m ∈ p.support, Short ρ t m.support) :
    ∃ M, #M ≤ #p.support ∧ ∀ x z, PC.Rectangle.Expansion M t
      (fun y => sectionValue e U a ρ w p x y z) := by
  let tag (m : Literal (Bit I b) →₀ ℕ) := pattern e U a ρ m.support
  refine ⟨p.support.image tag, card_image_le, fun x z => ?_⟩
  let h (m : Literal (Bit I b) →₀ ℕ) (y : Table U b) :=
    if Holds m.support (place ρ (raw e U a w x y z)) then p.coeff m else 0
  refine ⟨fun T => ∑ m ∈ p.support with tag m = T, h m, ?_, ?_⟩
  · rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem tag hi)]
    funext y
    unfold sectionValue value
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, monomial_value, Finset.sum_apply, h]
  · refine fun R _ => ⟨?_, ?_⟩
    · refine sum_mem_lowDegree _ fun m hm => ?_
      obtain ⟨_, rfl⟩ := mem_filter.mp hm
      refine mem_lowDegree_of_dependsOn (S := (pattern e U a ρ m.support).support) ?_ le_rfl
      intro u v eq
      have same := raw_local (w := w) (x := x) (z := z) (T := m.support) eq
      exact if_congr ⟨fun hit l hl => (same _ hl).symm.trans (hit l hl),
        fun hit l hl => (same _ hl).trans (hit l hl)⟩ rfl rfl
    · intro y ne
      simp only [Finset.sum_apply] at ne
      obtain ⟨m, hm, live⟩ := exists_ne_zero_of_sum_ne_zero ne
      obtain ⟨hp, rfl⟩ := mem_filter.mp hm
      have hit : Holds m.support (place ρ (raw e U a w x y z)) := by
        by_contra no
        simp [h, no] at live
      exact (mismatch hit).trans (short _ hp _ hit)

open scoped Classical in
omit [Fintype I] in
private def asSection (e : Fin n ≃ I) (U : Finset (Fin n)) (a : Pattern I d)
    (w : I → Block b) (eq : a.bits = bit w)
    (outside : ∀ j ∉ U, e j ∈ a.vars)
    (x : Fin n → Fin (2 ^ b)) (y : Table U b) : Section a b where
  word := words e U a w x y
  fixed i hi _ _ := by simp [words, hi]
  decode σ h := by
    funext i
    by_cases hi : i ∈ a.vars
    · rw [h i hi, eq]
      simp [words, hi, bit]
    · have hU : e.symm i ∈ U := by
        by_contra hn
        exact hi (by simpa using outside _ hn)
      simp [bit, words, hi, hU]

private def pull (e : Fin n ≃ I) (U : Finset (Fin n)) (H : I → Finset J)
    (F : Set (Pattern I d)) (a : Pattern I d) (K : Type) [Field K] :=
  {g : (U → Bool) → K |
    (fun x : I → Bool => g (fun j => x (e j))) ∈ PC.cubeDerivable (Axioms H F a K) d}

private theorem pull_hard (K : Type) [Field K] (e : Fin n ≃ I) (U : Finset (Fin n))
    (st : Stable H F) (ha : a ∉ F) (hd : 0 < d) :
    (1 : (U → Bool) → K) ∉ PC.cubeDerivable (pull e U H F a K) d := by
  intro h
  apply base_hard K st ha hd
  let M := PC.cubeDerivable (Axioms H F a K) d
  apply (show PC.cubeDerivable (M : Set _) d ≤ M from PC.cubeDerivable_le
    (fun _ h _ => h) (fun _ _ h h' => PC.bitVal_mul_mem_cubeDerivable h h'))
  exact PC.cubeDerivable_comp (fun x : I → Bool => fun j : U => x (e j))
    (fun j => .inr (.inr ⟨e j, fun _ => rfl⟩)) (fun _ hg => .inr hg) h

private theorem logical (e : Fin n ≃ I) (U : Finset (Fin n))
    (ha : a ∉ F) (size : #a.vars ≤ 4 * t) (hd : t ≤ d)
    (eq : a.bits = bit w) (outside : ∀ j ∉ U, e j ∈ a.vars)
    (sub : scope P ⊆ a.vars) (hit : Holds P (place ρ w)) {p : Poly I b K}
    (short : ∀ m ∈ p.support, Short ρ t m.support) (der : Projects H F ρ t P p)
    (x : Fin n → Fin (2 ^ b)) (y : Table U b) :
    sectionValue e U a ρ w p x y ∈ PC.cubeDerivable (pull e U H F a K) d ∧
    sectionValue e U a ρ w p x y ∈ lowDegree K U t := by
  classical
  let v := asSection e U a w eq outside x y
  have fr : Fixed ρ P a v := ⟨sub, fun z => transfer hit (fun i hi => by
    simp [Section.atBits, v, asSection, words, sub hi])⟩
  have deg : sectionValue e U a ρ w p x y ∈ lowDegree K U t := by
    apply comp_mem_lowDegree (φ := fillBits e U) _ (section_low short v)
    intro i
    by_cases hi : e.symm i ∈ U
    · simpa only [fillBits, dite_eq_left hi] using (bitVal_mem_lowDegree (R := K) (⟨_, hi⟩ : U))
    · simpa only [fillBits, dite_eq_right hi] using
        (const_mem_lowDegree (ι := ↥U) 1 (bitVal K false))
  refine ⟨PC.mem_cubeDerivable_of_mem ?_ (lowDegree_mono hd deg), deg⟩
  have agree (σ : I → Bool) :
      raw e U a w x y (fun j => σ (e j)) = v.atBits σ := by
    funext i
    by_cases hi : e.symm i ∈ U
    · simp [raw, v, asSection, fillBits, hi, Section.atBits]
    · exact v.fixed i (by simpa using outside _ hi) _ _
  change (fun σ : I → Bool => value p (place ρ
    (raw e U a w x y (fun j => σ (e j))))) ∈ PC.cubeDerivable (Axioms H F a K) d
  simp only [agree]
  exact der a ha size v fr
open Cslib.Communication.Lifting

/-- Pair the address and data inputs of the two parties in base order. -/
@[expose] public def pair (e : Fin n ≃ I) (x : Fin n → Fin (2 ^ b))
    (y : Fin n → Fin (2 ^ b) → Bool) (i : I) : Block b := (x (e.symm i), y (e.symm i))

omit [Fintype I] in
private theorem diagonal (outside : ∀ j ∉ U, e j ∈ a.vars)
    (w : I → Block b) (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool) :
    raw e U a w x (PC.Rectangle.freeTable U y)
      (PC.Rectangle.freeTable U y ∘ PC.Rectangle.cells U x) = patch a w (pair e x y) := by
  classical
  funext i
  by_cases hi : i ∈ a.vars
  · simp [raw, words, patch, hi]
  have hu : e.symm i ∈ U := by
    by_contra hn
    exact hi (by simpa using outside _ hn)
  simp only [raw, words, hi, ite_false, hu, dite_true, fillBits, patch, pair]
  congr 1
  funext j
  by_cases h : j = x (e.symm i)
  · subst j; rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right h]; rfl

/-- A cited subset of violations cannot cover this rectangle. After pinning,
the address depends only on the left input, so the set of cited values can
be chosen separately for each left input. -/
public theorem escape (e : Fin n ≃ I) {D : ℕ} (box : DenseBox (2 ^ b) U D)
    (st : Stable H F) (ha : a ∉ F) (size : #a.vars ≤ 4 * t) (hd : t ≤ d) (pos : 0 < d)
    (eq : a.bits = bit w) (outside : ∀ j ∉ U, e j ∈ a.vars)
    (sub : scope P ⊆ a.vars) (hit : Holds P (place ρ w)) {p : Poly I b K}
    (short : ∀ m ∈ p.support, Short ρ t m.support) (der : Projects H F ρ t P p)
    (small : #p.support ≤ 2 ^ t)
    {R : Set (Bit I b → Bool)} (A : (Address I b → Bool) → Finset K)
    (room : ∀ x, #(A x) * (t + 3 * (t + (D + 1 + t))) ≤ d)
    (rangeBound : ∀ z, Holds P z → z ∈ R → value p z ∈ A (z ∘ Sum.inl))
    (bad : ∀ z ∈ R, value p z ≠ 0) :
    ∃ x ∈ box.X, ∃ y ∈ box.Y, place ρ (patch a w (pair e x y)) ∉ R := by
  obtain ⟨M, few, cols⟩ := expand_line e U a w short
  obtain ⟨left, right, glued⟩ := patch_players e a ρ w
  suffices PC.Rectangle.PolynomialReason box (fun x y =>
      place ρ (patch a w (pair e x y)) ∈ R) from this.escape
  refine ⟨K, inferInstance, t, t, d, t, pull e U H F a K, sectionValue e U a ρ w p,
    A ∘ left, M, pull_hard K e U st ha pos, fun x _ y =>
      logical e U ha size hd eq outside sub hit short der x y,
    fun x _ => cols x, few.trans small, fun x _ => room (left x), ?_⟩
  intro x hx y hy fail
  simp only [sectionValue, diagonal outside]
  have addr : place ρ (patch a w (pair e x y)) ∘ Sum.inl = left x :=
    congrArg (· ∘ Sum.inl) (glued x y).symm
  refine ⟨?_, bad _ fail⟩
  simpa only [Function.comp_apply, addr] using
    rangeBound _ (transfer hit (fun i hi => by simp [patch, sub hi])) fail


/-! ## Dense boxes below a pinned pattern -/

variable {r : ℕ} {S : Finset (Fin r)} {D : ℕ}

/-- Pin the blocks that a dense box fixes: a safe extension `c` of `a` and blocks `u` that agree
with `w` on `a` and with every pair of the box. -/
public theorem choose_pins (st : Stable H F) (e : Fin r ≃ I)
    (box : DenseBox (2 ^ b) Sᶜ D) (σ : Fin r → Bool)
    (ha : #a.vars ≤ 3 * t) (size : #S ≤ t) (hd : 4 * t ≤ d)
    (eq : a.bits = bit w)
    (pins : ∀ x ∈ box.X, ∀ y ∈ box.Y, ∀ i ∈ S, ind x y i = σ i)
    (safe : ∃ c : Pattern I d, c ∉ F ∧ ExtendsP a c ∧
      ∀ i ∈ S, e i ∈ c.vars ∧ σ i = c.bits (e i)) :
    ∃ (c : Pattern I d) (u : I → Block b), c ∉ F ∧ #c.vars ≤ 4 * t ∧
      c.bits = bit u ∧ a.vars ⊆ c.vars ∧ (∀ j ∈ S, e j ∈ c.vars) ∧
      (∀ i ∈ a.vars, u i = w i) ∧
      ∀ x ∈ box.X, ∀ y ∈ box.Y, patch c u (pair e x y) = patch a w (pair e x y) := by
  classical
  obtain ⟨l, hl, sub, match'⟩ := safe
  obtain ⟨x, hx⟩ := box.nonempty
  have ne := box.tables_nonempty
  obtain ⟨y, hy⟩ := ne
  let u := patch a w (pair e x y)
  let A := a.vars ∪ S.image e
  have hA : #A ≤ 4 * t :=
    (card_union_le _ _).trans ((Nat.add_le_add_left (card_image_le.trans size) _).trans (by omega))
  let c : Pattern I d := ⟨A, by omega, bit u⟩
  have eU (j : I) (hj : j ∈ a.vars) : u j = w j := by simp [u, patch, hj]
  have ok : matchesOn c l.bits := by
    intro i hi
    by_cases h : i ∈ a.vars
    · rw [sub.2 i h, eq]
      simp [c, bit, eU _ h]
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ((mem_union.mp hi).resolve_left h)
    rw [← (match' j hj).2, ← pins x hx y hy j hj]
    simp [c, bit, u, patch, pair, h, ind]
  have keep : A ⊆ l.vars := union_subset sub.1 (image_subset_iff.mpr fun j hj => (match' j hj).1)
  obtain ⟨z, hz⟩ := realizePattern st hl A (by omega)
  refine ⟨c, u, fun bad => hz.2.2 c bad Subset.rfl (fun i hi =>
    (hz.1 i (keep hi)).trans (ok i hi)), hA, rfl, subset_union_left,
    fun j hj => mem_union_right _ (mem_image_of_mem _ hj), eU, ?_⟩
  intro x' hx' y' hy'
  funext i
  by_cases h : i ∈ a.vars
  · simp [c, patch, A, h, eU _ h]
  by_cases h' : i ∈ S.image e
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp h'
    have h₁ := box.alice x hx x' hx' j (by simpa using hj)
    have h₂ := box.bob y hy y' hy' j (by simpa using hj)
    simp [c, u, patch, A, h, hj, pair, h₁, h₂]
  · simp [c, patch, A, h, h']

omit [Fintype I] in
/-- Every base assignment matching `a` is the output of some pair of the dense box. -/
public theorem realize_bits (e : Fin r ≃ I) (box : DenseBox (2 ^ b) Sᶜ D)
    (eq : a.bits = bit w) (outside : ∀ j ∈ S, e j ∈ a.vars)
    (z : I → Bool) (hz : matchesOn a z) :
    ∃ x ∈ box.X, ∃ y ∈ box.Y, bit (patch a w (pair e x y)) = z := by
  classical
  obtain ⟨x, hx, y, hy, hit⟩ := exists_forall_eq_of_isDense box.pos box.nonempty box.alice
    box.dense box.bob box.large (le_trans (by gcongr; linarith) box.space) (fun _ i => z (e i))
  refine ⟨x, hx, y, hy, ?_⟩
  funext i
  by_cases h : i ∈ a.vars
  · rw [hz i h, eq]
    simp [bit, patch, h]
  have hi : e.symm i ∈ Sᶜ := mem_compl.mpr (fun bad => h (by simpa using outside _ bad))
  simpa [bit, patch, pair, h] using hit (e.symm i) hi

omit [Fintype I] in
/-- A rectangle on which a cut fails gives an entire section on which
it fails. For each free block and bit, choose the word with least contribution
to the left side. The selected words need not lie in the rectangle. -/
public theorem failing_section (e : Fin r ≃ I) (box : DenseBox (2 ^ b) Sᶜ D)
    (eq : a.bits = bit w) (outside : ∀ j ∈ S, e j ∈ a.vars)
    (sub : scope P ⊆ a.vars) (hit : Holds P (place ρ w)) (L : Ineq (Bit I b))
    (fail : ∀ x ∈ box.X, ∀ y ∈ box.Y, ¬ L.Holds (place ρ (patch a w (pair e x y)))) :
    ∃ v : Section a b, Fixed ρ P a v ∧ ∀ z, ¬ L.Holds (place ρ (v.atBits z)) := by
  classical
  let _ := Fintype.ofEquiv _ e
  obtain ⟨weight, sum⟩ := additive L ρ
  have best (i : I) (c : Bool) : ∃ u : Block b, u.2 u.1 = c ∧
      ∀ p : Block b, p.2 p.1 = c → weight i p ≤ weight i u := by
    let T := univ.filter (fun p : Block b => p.2 p.1 = c)
    have ne : T.Nonempty := ⟨(⟨0, by positivity⟩, fun _ => c), by simp [T]⟩
    obtain ⟨u, hu, max⟩ := exists_max_image T (weight i) ne
    exact ⟨u, (mem_filter.mp hu).2, fun p hp => max _ (mem_filter.mpr ⟨mem_univ _, hp⟩)⟩
  choose word decode best using best
  let v : Section a b :=
    { word := fun i c => if i ∈ a.vars then w i else word i c
      fixed := fun i hi _ _ => by simp [hi]
      decode := by
        intro z hz
        funext i
        by_cases hi : i ∈ a.vars
        · simp [bit, hi, hz i hi, eq]
        · simp [bit, hi, decode] }
  refine ⟨v, ⟨sub, fun z => transfer hit (fun i hi => by simp [Section.atBits, v, sub hi])⟩, ?_⟩
  intro z
  let z' := fun i => if i ∈ a.vars then a.bits i else z i
  obtain ⟨x, hx, y, hy, same⟩ := realize_bits e box eq outside z' (fun i hi => by simp [z', hi])
  have le : -L.lhs (place ρ (patch a w (pair e x y))) ≤ -L.lhs (place ρ (v.atBits z)) := by
    rw [sum, sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ a.vars
    · simp [patch, v, Section.atBits, hi]
    · simp only [Section.atBits, v, hi, ite_false]
      exact best i _ _ ((congrFun same i).trans (ite_eq_right hi))
  exact fun good => fail x hx y hy (le_trans good (neg_le_neg_iff.mp le))

end
end Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Direct
