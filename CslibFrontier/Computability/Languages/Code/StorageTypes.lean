/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Languages.Code.MultitapeDecidability

/-!
# Automata with an abstract storage type

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, pp. 578–580] decide dependence
properties of regular languages with multi-input automata over an *abstract storage type* `𝔗`
(following [25] and [27] of the chapter, which we have not consulted). A storage type has a set `C`
of configurations, an initial configuration `c₀ ∈ C`, a set `T` of tests (maps from `C` into the
Booleans) and a set `I` of instructions (partial maps of `C` into `C`). A `𝔗-[n, X]`-automaton has
a finite control, `n` one-way input tapes over `X`, and one storage of type `𝔗`; it is
nondeterministic and accepts by final state. Definition 9.1 (p. 578) defines the emptiness and the
membership problem for `𝔗` on one-tape automata. Theorem 9.3 (p. 579) states that decidable
emptiness for `𝔗` makes `L(A) ∩ L₁ × ⋯ × Lₙ = ∅` decidable for every `𝔗-[n, X]`-automaton `A` and
regular `Lᵢ`, and Theorem 9.4 deduces that membership in a class `𝓛_D` of an `(n + 1)`-dependence
system `D` is decidable for regular languages when the relation `ω_D` is accepted by a
`𝔗-[n, X]`-automaton. The chapter cites [62] (not consulted) and gives no proofs; the proofs here
are original.

## The automaton model

The chapter describes the moves only informally: the input symbol, the state and the result of a
test determine whether the automaton reads, its next state, and a test or instruction to perform.
Here a transition (`StorageType.Trans`) has a source and a target state, reads one letter or none,
may require one test to return a given value, and may apply one instruction; it fires on a
configuration when the test has that value and the instruction is defined there. The transitions of
an automaton form a finite multiset, so that products with DFAs stay computable. A `𝔗-[n, X]`-
automaton is a one-tape automaton over the letters `Fin n × X` (a letter `(i, a)` reads `a` from
tape `i`); the tuple read along an input word `w` has `tapeWord i (w.map some)` on tape `i`, as in
`Cslib.Language.multitapeAccepts`. As there, components of accepted tuples may be empty, while the
chapter uses nonempty words. The configuration set is any type: the chapter's assumption that the
configurations are finitely specified and the tests and instructions effectively given (p. 578) is
reflected in the hypothesis of Theorem 9.3, a decision procedure for emptiness.

## Main definitions

* `Cslib.Language.StorageType`: an abstract storage type.
* `Cslib.Language.StorageType.Automaton`, `Automaton.accepts`, `Automaton.tuples`: automata with
  storage, their languages, and the relations of multi-tape automata.
* `Cslib.Language.StorageType.EmptinessDecider`, `MembershipDecider` (Definition 9.1).
* `Cslib.Language.StorageType.wordDFA`: the DFA accepting a single word.
* `Cslib.Language.StorageType.Automaton.inter`: the product with a DFA in the finite control.
* `Cslib.Language.StorageType.finiteState`: the storage type *finite state* of Table 9.2.

## Main results

* `Cslib.Language.StorageType.Automaton.accepts_inter`: the product accepts `L(A) ∩ L(M)`.
* `Cslib.Language.StorageType.membershipDeciderOfEmptinessDecider` and
  `Cslib.Language.StorageType.emptinessDeciderOfMembershipDecider`: the membership and the
  emptiness problem are equivalent (remark after Definition 9.1, p. 578).
* `Cslib.Language.StorageType.decidableTuplesInterPiEqEmpty` (Theorem 9.3).
* `Cslib.Language.StorageType.decidableNotMemOfTuples` (Theorem 9.4).
* `Cslib.Language.StorageType.emptinessDeciderOfFintype`: emptiness is decidable for every
  storage type with finitely many configurations, in particular for `finiteState`.

`CslibFrontier.Computability.Languages.Code.StorageTypesPushdown` defines the storage type pushdown
and proves that its emptiness problem is decidable.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

/-- **[JurgensenKonstantinidis1997, p. 578]** An abstract storage type: configurations with an
initial one, tests mapping configurations to the Booleans, and instructions acting as partial maps
on configurations. -/
structure StorageType where
  /-- The storage configurations. -/
  Config : Type
  /-- The initial configuration. -/
  init : Config
  /-- The names of the tests. -/
  Test : Type
  /-- The names of the instructions. -/
  Instr : Type
  /-- The value of a test on a configuration. -/
  test : Test → Config → Bool
  /-- The partial map of an instruction. -/
  instr : Instr → Config → Option Config

namespace StorageType

variable {S : StorageType} {Γ Q : Type}

/-- A transition of an automaton with storage type `S`: from `src` to `dst`, reading `read` (no
letter for `none`), firing only if the test of `guard` has the given value, and applying `instr`
(no instruction for `none`). -/
structure Trans (S : StorageType) (Γ Q : Type) where
  /-- The source state. -/
  src : Q
  /-- The letter read, if any. -/
  read : Option Γ
  /-- The test required to have the given value, if any. -/
  guard : Option (S.Test × Bool)
  /-- The instruction applied, if any. -/
  instr : Option S.Instr
  /-- The target state. -/
  dst : Q

/-- Whether a configuration passes an optional test requirement. -/
def guardOk (S : StorageType) : Option (S.Test × Bool) → S.Config → Bool
  | none, _ => true
  | some g, c => S.test g.1 c == g.2

/-- The result of applying an optional instruction. -/
def apply (S : StorageType) : Option S.Instr → S.Config → Option S.Config
  | none, c => some c
  | some i, c => S.instr i c

/-- A transition fires on `c` and leaves the configuration `c'`. -/
def Fires (t : S.Trans Γ Q) (c c' : S.Config) : Prop :=
  S.guardOk t.guard c = true ∧ S.apply t.instr c = some c'

instance [DecidableEq S.Config] (t : S.Trans Γ Q) (c c' : S.Config) : Decidable (Fires t c c') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- An automaton with storage type `S` over the input letters `Γ` with states `Q`: a start state,
the accepting states, and a finite multiset of transitions. -/
structure Automaton (S : StorageType) (Γ Q : Type) where
  /-- The start state. -/
  start : Q
  /-- Whether a state is accepting. -/
  accept : Q → Bool
  /-- The transitions. -/
  trans : Multiset (S.Trans Γ Q)

namespace Automaton

/-- `A.Reaches q c w q' c'`: some computation of `A` leads from state `q` and configuration `c` to
`q'` and `c'` reading the word `w`. -/
inductive Reaches (A : S.Automaton Γ Q) : Q → S.Config → List Γ → Q → S.Config → Prop
  | refl (q : Q) (c : S.Config) : Reaches A q c [] q c
  | step {t : S.Trans Γ Q} {c c' : S.Config} {w : List Γ} {q' : Q} {c'' : S.Config} :
      t ∈ A.trans → Fires t c c' → Reaches A t.dst c' w q' c'' →
      Reaches A t.src c (t.read.toList ++ w) q' c''

/-- The language of `A`: the words read along computations from the start state and the initial
configuration to an accepting state. -/
def accepts (A : S.Automaton Γ Q) : Set (List Γ) :=
  {w | ∃ q c, A.Reaches A.start S.init w q c ∧ A.accept q = true}

theorem Reaches.trans {A : S.Automaton Γ Q} {q₁ q₂ q₃ : Q} {c₁ c₂ c₃ : S.Config}
    {w₁ w₂ : List Γ} (h₁ : A.Reaches q₁ c₁ w₁ q₂ c₂) (h₂ : A.Reaches q₂ c₂ w₂ q₃ c₃) :
    A.Reaches q₁ c₁ (w₁ ++ w₂) q₃ c₃ := by
  induction h₁ with
  | refl => exact h₂
  | step ht hf _ ih => rw [List.append_assoc]; exact .step ht hf (ih h₂)

/-- The `n`-ary relation of a `𝔗-[n, X]`-automaton, given as an automaton over the letters
`Fin n × X`: the tuples of words read on the tapes along its accepted inputs. -/
def tuples {n : ℕ} {X : Type} (A : S.Automaton (Fin n × X) Q) : Set (Fin n → List X) :=
  {t | ∃ w ∈ A.accepts, ∀ i, tapeWord i (w.map some) = t i}

/-! ### The product with a DFA -/

section Inter

variable {σ : Type} [Fintype σ]

/-- The transition of `A.inter M` that runs `t` in `A` and moves `M` from `s` along the letter
read by `t`. -/
def liftTrans (M : DFA Γ σ) (p : S.Trans Γ Q × σ) : S.Trans Γ (Q × σ) :=
  ⟨(p.1.src, p.2), p.1.read, p.1.guard, p.1.instr, (p.1.dst, M.evalFrom p.2 p.1.read.toList)⟩

/-- The product of `A` with a DFA `M` in the finite control; it accepts `L(A) ∩ L(M)`
(`accepts_inter`) and has the same storage. -/
def inter (A : S.Automaton Γ Q) (M : DFA Γ σ) [DecidablePred (· ∈ M.accept)] :
    S.Automaton Γ (Q × σ) where
  start := (A.start, M.start)
  accept p := A.accept p.1 && decide (p.2 ∈ M.accept)
  trans := (A.trans ×ˢ (Finset.univ : Finset σ).val).map (liftTrans M)

variable {A : S.Automaton Γ Q} {M : DFA Γ σ} [DecidablePred (· ∈ M.accept)]

private theorem reaches_inter_imp {p p' : Q × σ} {c c' : S.Config} {w : List Γ}
    (h : (A.inter M).Reaches p c w p' c') :
    A.Reaches p.1 c w p'.1 c' ∧ p'.2 = M.evalFrom p.2 w := by
  induction h with
  | refl => exact ⟨.refl _ _, rfl⟩
  | step ht hf _ ih =>
    obtain ⟨⟨t₀, s₀⟩, hmem, rfl⟩ := Multiset.mem_map.mp ht
    refine ⟨.step (Multiset.mem_product.mp hmem).1 hf ih.1, ?_⟩
    rw [ih.2]
    exact (DFA.evalFrom_of_append M s₀ _ _).symm

private theorem reaches_inter_of {q q' : Q} {c c' : S.Config} {w : List Γ}
    (h : A.Reaches q c w q' c') (s : σ) :
    (A.inter M).Reaches (q, s) c w (q', M.evalFrom s w) c' := by
  induction h generalizing s with
  | refl => exact .refl _ _
  | @step t c₁ c₂ w q₂ c₃ ht hf _ ih =>
    have hmem : liftTrans M (t, s) ∈ (A.inter M).trans :=
      Multiset.mem_map_of_mem _ (Multiset.mem_product.mpr ⟨ht, Finset.mem_univ s⟩)
    have := Reaches.step hmem hf (ih (M.evalFrom s t.read.toList))
    rwa [← DFA.evalFrom_of_append] at this

/-- The product of `A` with a DFA `M` accepts `L(A) ∩ L(M)`. -/
theorem accepts_inter : (A.inter M).accepts = A.accepts ∩ (M.accepts : Set (List Γ)) := by
  ext w
  constructor
  · rintro ⟨⟨q, s⟩, c, hr, hacc⟩
    obtain ⟨hr, rfl⟩ := reaches_inter_imp hr
    simp only [inter, Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact ⟨⟨q, c, hr, hacc.1⟩, hacc.2⟩
  · rintro ⟨⟨q, c, hr, hacc⟩, hM⟩
    refine ⟨(q, M.evalFrom M.start w), c, reaches_inter_of hr M.start, ?_⟩
    simp only [inter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hacc, hM⟩

end Inter

end Automaton

/-! ### Definition 9.1 -/

/-- **[JurgensenKonstantinidis1997, Definition 9.1, p. 578]** A decision procedure for the
emptiness problem of `S`: for every one-tape automaton with storage type `S`, finitely many states
and a finite input alphabet, whether its language is empty. -/
def EmptinessDecider (S : StorageType) : Type 1 :=
  ∀ {Γ Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]
    (A : S.Automaton Γ Q), Decidable (A.accepts = ∅)

/-- **[JurgensenKonstantinidis1997, Definition 9.1, p. 578]** A decision procedure for the
membership problem of `S`: for every one-tape automaton with storage type `S`, finitely many states
and a finite input alphabet, and every input word, whether the automaton accepts the word. -/
def MembershipDecider (S : StorageType) : Type 1 :=
  ∀ {Γ Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]
    (A : S.Automaton Γ Q) (w : List Γ), Decidable (w ∈ A.accepts)

/-! ### Membership and emptiness -/

section MemEmpty

variable [DecidableEq Γ]

/-- The DFA accepting exactly the word `w`: its state counts the letters of `w` read so far, and
`none` is a dead state. -/
def wordDFA (w : List Γ) : DFA Γ (Option (Fin (w.length + 1))) where
  step s a := s.bind fun i =>
    if h : (i : ℕ) < w.length then
      if w[(i : ℕ)] = a then some ⟨i + 1, by omega⟩ else none
    else none
  start := some 0
  accept := {s | s = some (Fin.last _)}

instance (w : List Γ) : DecidablePred (· ∈ (wordDFA w).accept) := fun s =>
  inferInstanceAs (Decidable (s = _))

private theorem evalFrom_wordDFA_none (w v : List Γ) : (wordDFA w).evalFrom none v = none := by
  induction v with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem step_wordDFA_some (w : List Γ) (i : Fin (w.length + 1)) (a : Γ) :
    (wordDFA w).step (some i) a = if h : (i : ℕ) < w.length then
      if w[(i : ℕ)] = a then some ⟨i + 1, by omega⟩ else none
    else none := rfl

private theorem evalFrom_wordDFA_eq_last (w v : List Γ) (i : Fin (w.length + 1)) :
    (wordDFA w).evalFrom (some i) v = some (Fin.last _) ↔ v = w.drop i := by
  induction v generalizing i with
  | nil =>
    have := i.isLt
    rw [DFA.evalFrom_nil, Option.some.injEq, Fin.ext_iff, Fin.val_last, eq_comm (a := []),
      List.drop_eq_nil_iff]
    omega
  | cons a v ih =>
    rw [DFA.evalFrom_cons, step_wordDFA_some]
    by_cases hi : (i : ℕ) < w.length
    · simp only [hi, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons hi, List.cons.injEq]
      split_ifs with ha
      · exact (ih _).trans ⟨fun h => ⟨ha.symm, h⟩, And.right⟩
      · rw [evalFrom_wordDFA_none]
        exact ⟨fun h => absurd h (by simp), fun h => absurd h.1.symm ha⟩
    · simp only [hi, ↓reduceDIte]
      rw [evalFrom_wordDFA_none, List.drop_eq_nil_of_le (by omega)]
      simp

theorem accepts_wordDFA (w : List Γ) : ((wordDFA w).accepts : Set (List Γ)) = {w} := by
  ext v
  exact evalFrom_wordDFA_eq_last w v 0

/-- Original: one direction of the remark after [JurgensenKonstantinidis1997, Definition 9.1,
p. 578] that the membership and the emptiness problem of a storage type are equivalent: a word is
accepted iff the product with the DFA of the word accepts something. -/
def membershipDeciderOfEmptinessDecider (dec : S.EmptinessDecider) : S.MembershipDecider :=
  fun A w => @decidable_of_iff _ _ (show ¬ (A.inter (wordDFA w)).accepts = ∅ ↔ w ∈ A.accepts by
    rw [Automaton.accepts_inter]
    constructor
    · intro h
      obtain ⟨v, hv, hv'⟩ := Set.ne_empty_iff_nonempty.mp h
      rwa [(evalFrom_wordDFA_eq_last w v 0).mp hv'] at hv
    · exact fun hw h => Set.eq_empty_iff_forall_notMem.mp h w
        ⟨hw, (evalFrom_wordDFA_eq_last w w 0).mpr rfl⟩)
    (@instDecidableNot _ (dec (A.inter (wordDFA w))))

end MemEmpty

/-- The automaton that runs the transitions of `A` without reading input. -/
def Automaton.eraseReads (A : S.Automaton Γ Q) : S.Automaton Γ Q where
  start := A.start
  accept := A.accept
  trans := A.trans.map fun t => { t with read := none }

private theorem reaches_eraseReads {A : S.Automaton Γ Q} {q q' : Q} {c c' : S.Config}
    {w : List Γ} (h : A.Reaches q c w q' c') : A.eraseReads.Reaches q c [] q' c' := by
  induction h with
  | refl => exact .refl _ _
  | @step t _ _ _ _ _ ht hf _ ih =>
    exact .step (t := ⟨t.src, none, t.guard, t.instr, t.dst⟩) (Multiset.mem_map_of_mem _ ht) hf ih

private theorem exists_reaches_of_eraseReads {A : S.Automaton Γ Q} {q q' : Q} {c c' : S.Config}
    {v : List Γ} (h : A.eraseReads.Reaches q c v q' c') : ∃ w, A.Reaches q c w q' c' := by
  induction h with
  | refl => exact ⟨[], .refl _ _⟩
  | step ht hf _ ih =>
    obtain ⟨t₀, ht₀, rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, .step (t := t₀) ht₀ hf hw⟩

/-- The language of `A` is empty iff the automaton without input reads does not accept the empty
word. -/
theorem Automaton.accepts_eq_empty_iff_eraseReads (A : S.Automaton Γ Q) :
    A.accepts = ∅ ↔ [] ∉ A.eraseReads.accepts := by
  rw [Set.eq_empty_iff_forall_notMem, ← not_exists, not_iff_not]
  constructor
  · rintro ⟨w, q, c, hr, hacc⟩
    exact ⟨q, c, reaches_eraseReads hr, hacc⟩
  · rintro ⟨q, c, hr, hacc⟩
    obtain ⟨w, hw⟩ := exists_reaches_of_eraseReads hr
    exact ⟨w, q, c, hw, hacc⟩

/-- Original: the other direction of the remark after [JurgensenKonstantinidis1997,
Definition 9.1, p. 578]: decidable membership gives decidable emptiness, by asking whether the
automaton without input reads accepts the empty word. -/
def emptinessDeciderOfMembershipDecider (dec : S.MembershipDecider) : S.EmptinessDecider :=
  fun A => @decidable_of_iff _ _ A.accepts_eq_empty_iff_eraseReads.symm
    (@instDecidableNot _ (dec A.eraseReads []))

/-! ### Theorem 9.3 -/

section Pi

variable {n : ℕ} {X : Type} {σ : Fin n → Type}

/-- The DFA over the letters `Fin n × X` that runs the DFA `M i` on the letters for tape `i`. -/
def piDFA (M : ∀ i, DFA X (σ i)) : DFA (Fin n × X) (∀ i, σ i) where
  step s a := Function.update s a.1 ((M a.1).step (s a.1) a.2)
  start i := (M i).start
  accept := {s | ∀ i, s i ∈ (M i).accept}

instance (M : ∀ i, DFA X (σ i)) [∀ i, DecidablePred (· ∈ (M i).accept)] :
    DecidablePred (· ∈ (piDFA M).accept) :=
  fun s => inferInstanceAs (Decidable (∀ i, s i ∈ (M i).accept))

theorem evalFrom_piDFA (M : ∀ i, DFA X (σ i)) (s : ∀ i, σ i) (w : List (Fin n × X)) :
    (piDFA M).evalFrom s w = fun i => (M i).evalFrom (s i) (tapeWord i (w.map some)) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨j, x⟩ := a
    rw [DFA.evalFrom_cons, ih]
    funext i
    simp only [List.map_cons, tapeWord_cons_some]
    by_cases h : j = i
    · subst h
      simp only [piDFA, Function.update_self, ite_true, DFA.evalFrom_cons]
    · simp only [piDFA, Function.update_of_ne (Ne.symm h), h, ite_false]

/-- The relation of a `𝔗-[n, X]`-automaton `A` meets `L(M₁) × ⋯ × L(Mₙ)` iff the product of `A`
with `piDFA M` accepts some word. -/
theorem tuples_inter_pi_eq_empty_iff {Q : Type} (A : S.Automaton (Fin n × X) Q)
    [∀ i, Fintype (σ i)] (M : ∀ i, DFA X (σ i)) [∀ i, DecidablePred (· ∈ (M i).accept)] :
    A.tuples ∩ (Set.univ.pi fun i => ((M i).accepts : Set (List X))) = ∅ ↔
      (A.inter (piDFA M)).accepts = ∅ := by
  simp only [Automaton.accepts_inter, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h w ⟨hw, hM⟩
    refine h (fun i => tapeWord i (w.map some)) ⟨⟨w, hw, fun _ => rfl⟩, fun i _ => ?_⟩
    have : (piDFA M).evalFrom (piDFA M).start w ∈ (piDFA M).accept := hM
    rw [evalFrom_piDFA] at this
    exact this i
  · rintro h t ⟨⟨w, hw, ht⟩, hM⟩
    refine h w ⟨hw, ?_⟩
    change (piDFA M).evalFrom (piDFA M).start w ∈ (piDFA M).accept
    rw [evalFrom_piDFA]
    intro i
    change (M i).evalFrom (M i).start _ ∈ (M i).accept
    rw [ht i]
    exact hM i (Set.mem_univ i)

/-- **[JurgensenKonstantinidis1997, Theorem 9.3, p. 579]** If the emptiness problem of `S` is
decidable, then for every `𝔗-[n, X]`-automaton `A` with finitely many states over a finite
alphabet and finite DFAs `M₁, …, Mₙ`, it is decidable whether `L(A) ∩ L(M₁) × ⋯ × L(Mₙ)` is empty.
The reduction (a product in the finite control) is original. -/
def decidableTuplesInterPiEqEmpty (dec : S.EmptinessDecider) [Fintype X] [DecidableEq X]
    {Q : Type} [Fintype Q] [DecidableEq Q] (A : S.Automaton (Fin n × X) Q)
    [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] (M : ∀ i, DFA X (σ i))
    [∀ i, DecidablePred (· ∈ (M i).accept)] :
    Decidable (A.tuples ∩ (Set.univ.pi fun i => ((M i).accepts : Set (List X))) = ∅) :=
  @decidable_of_iff _ _ (tuples_inter_pi_eq_empty_iff A M).symm (dec (A.inter (piDFA M)))

/-! ### Theorem 9.4 -/

/-- **[JurgensenKonstantinidis1997, Theorem 9.4, p. 579]** Let `D` be an `(n + 1)`-dependence
system and `S` a storage type with decidable emptiness problem, and let `A` be a
`𝔗-[n, X]`-automaton with finitely many states whose relation satisfies the two conditions on `ω_D`
of p. 579. Then `D`-independence of the language of a finite DFA is decidable. -/
def decidableNotMemOfTuples (dec : S.EmptinessDecider) [Fintype X] [DecidableEq X]
    {Q : Type} [Fintype Q] [DecidableEq Q] {D : Set (Set (List X))}
    (A : S.Automaton (Fin n × X) Q) (hD : IsNDependenceSystem (n + 1) D)
    (hω : ∀ t ∈ A.tuples, Set.range t ∈ D)
    (hωD : ∀ L ∈ D, L.encard ≤ n → ∃ t ∈ A.tuples, Set.range t = L)
    {τ : Type} [Fintype τ] [DecidableEq τ] (M : DFA X τ) [DecidablePred (· ∈ M.accept)] :
    Decidable ((M.accepts : Set (List X)) ∉ D) :=
  @decidable_of_iff _ _ (notMem_iff_inter_pi_eq_empty hD hω hωD M.accepts).symm
    (decidableTuplesInterPiEqEmpty (σ := fun _ => τ) dec A fun _ => M)

end Pi

/-! ### Finitely many configurations -/

section Finite

variable [DecidableEq S.Config] [DecidableEq Q]

/-- Some transition of `A` leads from state and configuration `x` to `y`. -/
def CanMove (A : S.Automaton Γ Q) (x y : Q × S.Config) : Prop :=
  ∃ t ∈ A.trans, t.src = x.1 ∧ t.dst = y.1 ∧ Fires t x.2 y.2

instance (A : S.Automaton Γ Q) (x y : Q × S.Config) : Decidable (CanMove A x y) :=
  Multiset.decidableExistsMultiset

/-- The DFA that reads pairs of a state and a configuration of `A` and follows a computation
through them; `none` is a dead state for impossible moves. -/
def guessDFA (A : S.Automaton Γ Q) : DFA (Q × S.Config) (Option (Q × S.Config)) where
  step x y := x.bind fun x =>
    if CanMove A x y then some y else none
  start := some (A.start, S.init)
  accept := {x | x.any (fun x => A.accept x.1) = true}

variable {A : S.Automaton Γ Q}

private theorem evalFrom_guessDFA_none (v : List (Q × S.Config)) :
    (guessDFA A).evalFrom none v = none := by
  induction v with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem exists_evalFrom_guessDFA {q q' : Q} {c c' : S.Config} {w : List Γ}
    (h : A.Reaches q c w q' c') :
    ∃ v, (guessDFA A).evalFrom (some (q, c)) v = some (q', c') := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @step t c₁ c₂ w q₂ c₃ ht hf _ ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨(t.dst, c₂) :: v, ?_⟩
    rw [DFA.evalFrom_cons]
    convert hv using 2
    simp only [guessDFA, Option.bind_some, ite_eq_left_iff]
    exact fun hn => absurd ⟨t, ht, rfl, rfl, hf⟩ hn

private theorem exists_reaches_of_evalFrom_guessDFA (v : List (Q × S.Config))
    {q q' : Q} {c c' : S.Config} (h : (guessDFA A).evalFrom (some (q, c)) v = some (q', c')) :
    ∃ w, A.Reaches q c w q' c' := by
  induction v generalizing q c with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨[], .refl _ _⟩
  | cons y v ih =>
    rw [DFA.evalFrom_cons] at h
    simp only [guessDFA, Option.bind_some] at h
    split_ifs at h with hy
    · obtain ⟨t, ht, rfl, hdst, hf⟩ := hy
      obtain ⟨w, hw⟩ := ih h
      rw [← hdst] at hw
      exact ⟨_, .step ht hf hw⟩
    · exact absurd ((evalFrom_guessDFA_none (A := A) v).symm.trans h) (by simp)

theorem accepts_eq_empty_iff_guessDFA (A : S.Automaton Γ Q) :
    A.accepts = ∅ ↔
      ¬ Cslib.ForMathlib.DFA.ReachesFrom (guessDFA A) (some (A.start, S.init))
        (· ∈ (guessDFA A).accept) := by
  rw [Set.eq_empty_iff_forall_notMem, not_iff_not.symm, not_not]
  simp only [not_forall, not_not, Cslib.ForMathlib.DFA.ReachesFrom]
  constructor
  · rintro ⟨w, q, c, hr, hacc⟩
    obtain ⟨v, hv⟩ := exists_evalFrom_guessDFA hr
    exact ⟨v, by rw [hv]; exact hacc⟩
  · rintro ⟨v, hv⟩
    rcases he : (guessDFA A).evalFrom (some (A.start, S.init)) v with
      _ | ⟨q, c⟩
    · rw [he] at hv
      exact absurd hv (by simp [guessDFA])
    · rw [he] at hv
      obtain ⟨w, hw⟩ := exists_reaches_of_evalFrom_guessDFA v he
      exact ⟨w, q, c, hw, hv⟩

end Finite

/-- Emptiness is decidable for every storage type with finitely many configurations and decidable
equality of configurations, by reachability in the finite graph of states and configurations. -/
def emptinessDeciderOfFintype (S : StorageType) [Fintype S.Config] [DecidableEq S.Config] :
    S.EmptinessDecider := fun A =>
  have : DecidablePred (· ∈ (guessDFA A).accept) := fun _ =>
    inferInstanceAs (Decidable (_ = true))
  decidable_of_iff _ (accepts_eq_empty_iff_guessDFA A).symm

/-- **[JurgensenKonstantinidis1997, Table 9.2, p. 580]** The storage type *finite state*: a single
configuration, no tests and no instructions. -/
def finiteState : StorageType where
  Config := Unit
  init := ()
  Test := Empty
  Instr := Empty
  test e := e.elim
  instr e := e.elim

instance : Fintype finiteState.Config := inferInstanceAs (Fintype Unit)

instance : DecidableEq finiteState.Config := inferInstanceAs (DecidableEq Unit)

/-- The emptiness problem of the storage type finite state is decidable. -/
def emptinessDeciderFiniteState : finiteState.EmptinessDecider :=
  emptinessDeciderOfFintype finiteState

end StorageType

end Cslib.Language
