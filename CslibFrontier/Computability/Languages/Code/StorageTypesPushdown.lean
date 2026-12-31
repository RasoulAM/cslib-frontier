/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Languages.Code.StorageTypes
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid

/-!
# The storage type pushdown

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, pp. 578–579] build their abstract
storage types from pushdowns: the tests check the topmost stack symbol and the instructions push a
symbol or pop the stack. They note that the emptiness problem is decidable for pushdown
`[1, X]`-automata because these accept the context-free languages. This module defines the storage
type `pushdown Z` over a stack alphabet `Z` and proves directly that its emptiness problem is
decidable, so that Theorems 9.3 and 9.4 (`StorageType.decidableTuplesInterPiEqEmpty`,
`StorageType.decidableNotMemOfTuples`) apply to pushdown `[n, X]`-automata.

The decision procedure is a saturation and is original here (it is the usual summary construction
for pushdown systems, not the route through context-free languages cited in the chapter). Since a
test sees only the topmost symbol, a computation that starts and ends on the same stack `γ` and
never pops below it depends on `γ` only through its top symbol `b`. The summaries `Summ A b p q`
collect the pairs of states joined by such computations; `AccR A p b` says that an accepting state
is reachable from `p` above a stack with top `b`, by summaries and pushes that are never popped.
Both are inductive predicates over finite types, computed by iterating their rules until nothing
changes.

The stack rows of Table 9.2 (p. 580) use the storage type *stack*, on which symbols below the top
can also be read; that storage type is not covered here.

## Main definitions

* `Cslib.Language.StorageType.pushdown`: the storage type pushdown over a stack alphabet.
* `Cslib.Language.StorageType.Summ`, `Cslib.Language.StorageType.AccR`: summaries and
  accepting-state reachability.

## Main results

* `Cslib.Language.StorageType.accepts_eq_empty_iff_not_accR`: an automaton with pushdown storage
  accepts nothing iff `AccR A A.start none` fails.
* `Cslib.Language.StorageType.emptinessDeciderPushdown`: the emptiness problem of the storage
  type pushdown is decidable (for a finite stack alphabet).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

namespace StorageType

/-- The instructions of a pushdown: push a symbol, or pop the topmost symbol. -/
inductive PDInstr (Z : Type) where
  /-- Push a symbol. -/
  | push (z : Z)
  /-- Pop the topmost symbol; undefined on the empty stack. -/
  | pop
  deriving DecidableEq

variable {Z Γ Q : Type} [DecidableEq Z]

/-- **[JurgensenKonstantinidis1997, pp. 578–579]** The storage type pushdown over the stack
alphabet `Z`: a configuration is a stack (its head is the top), initially empty; the test `τ`
checks that the topmost symbol is `τ` (`none` for the empty stack), and the instructions push a
symbol or pop the stack. -/
@[expose] def pushdown (Z : Type) [DecidableEq Z] : StorageType where
  Config := List Z
  init := []
  Test := Option Z
  Instr := PDInstr Z
  test τ c := decide (c.head? = τ)
  instr
    | .push z, c => some (z :: c)
    | .pop, [] => none
    | .pop, _ :: c => some c

/-- An optional test requirement, evaluated on a stack with top `b`. -/
@[expose] def gOk : Option (Option Z × Bool) → Option Z → Bool
  | none, _ => true
  | some g, b => decide (b = g.1) == g.2

theorem guardOk_pushdown (g : Option ((pushdown Z).Test × Bool)) (c : (pushdown Z).Config) :
    (pushdown Z).guardOk g c = gOk g (List.head? c) := by
  cases g <;> rfl

variable (A : (pushdown Z).Automaton Γ Q)

/-- Summaries: `Summ A b p q` holds when some computation of `A` leads from `p` to `q`, starting
and ending on the same stack with top `b` and never popping below it. -/
inductive Summ : Option Z → Q → Q → Prop
  | refl (b : Option Z) (p : Q) : Summ b p p
  | nop {b : Option Z} {t : (pushdown Z).Trans Γ Q} {q : Q} : t ∈ A.trans → t.instr = none →
      gOk t.guard b = true → Summ b t.dst q → Summ b t.src q
  | nest {b : Option Z} {t t' : (pushdown Z).Trans Γ Q} {z : Z} {q : Q} : t ∈ A.trans →
      t.instr = some (.push z) → gOk t.guard b = true → Summ (some z) t.dst t'.src →
      t' ∈ A.trans → t'.instr = some .pop → gOk t'.guard (some z) = true → Summ b t'.dst q →
      Summ b t.src q

/-- `AccR A p b`: from `p` above a stack with top `b`, some computation that never pops below
that stack reaches an accepting state. -/
inductive AccR : Q → Option Z → Prop
  | here {p : Q} {b : Option Z} : A.accept p = true → AccR p b
  | summ {p q : Q} {b : Option Z} : Summ A b p q → AccR q b → AccR p b
  | push {b : Option Z} {t : (pushdown Z).Trans Γ Q} {z : Z} : t ∈ A.trans →
      t.instr = some (.push z) → gOk t.guard b = true → AccR t.dst (some z) → AccR t.src b

variable {A}

theorem Summ.trans' {b : Option Z} {p q r : Q} (h₁ : Summ A b p q) (h₂ : Summ A b q r) :
    Summ A b p r := by
  induction h₁ with
  | refl => exact h₂
  | nop ht hi hg _ ih => exact .nop ht hi hg (ih h₂)
  | nest ht hi hg hs ht' hi' hg' _ _ ih => exact .nest ht hi hg hs ht' hi' hg' (ih h₂)

/-! ### Soundness -/

theorem Summ.exists_reaches {b : Option Z} {p q : Q} (h : Summ A b p q) (γ : List Z)
    (hγ : γ.head? = b) : ∃ w, A.Reaches p γ w q γ := by
  induction h generalizing γ with
  | refl => exact ⟨[], .refl _ _⟩
  | @nop b t q ht hi hg _ ih =>
    obtain ⟨w, hw⟩ := ih γ hγ
    have hf : Fires t γ γ := by
      refine ⟨?_, ?_⟩
      · exact (guardOk_pushdown _ _).trans (hγ ▸ hg)
      · rw [hi]; rfl
    exact ⟨_, .step ht hf hw⟩
  | @nest b t t' z q ht hi hg _ ht' hi' hg' _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁ (z :: γ) rfl
    obtain ⟨w₂, hw₂⟩ := ih₂ γ hγ
    have hf : Fires t γ (z :: γ) := by
      refine ⟨?_, ?_⟩
      · exact (guardOk_pushdown _ _).trans (hγ ▸ hg)
      · rw [hi]; rfl
    have hf' : Fires t' (z :: γ) γ := by
      refine ⟨?_, ?_⟩
      · exact (guardOk_pushdown _ _).trans hg'
      · rw [hi']; rfl
    exact ⟨_, .step ht hf (hw₁.trans (.step ht' hf' hw₂))⟩

theorem AccR.exists_reaches {p : Q} {b : Option Z} (h : AccR A p b) (γ : List Z)
    (hγ : γ.head? = b) : ∃ w q c, A.Reaches p γ w q c ∧ A.accept q = true := by
  induction h generalizing γ with
  | here hacc => exact ⟨[], _, _, .refl _ _, hacc⟩
  | summ hs _ ih =>
    obtain ⟨w₁, hw₁⟩ := hs.exists_reaches γ hγ
    obtain ⟨w₂, q, c, hw₂, hacc⟩ := ih γ hγ
    exact ⟨_, q, c, hw₁.trans hw₂, hacc⟩
  | @push b t z ht hi hg _ ih =>
    obtain ⟨w, q, c, hw, hacc⟩ := ih (z :: γ) rfl
    have hf : Fires t γ (z :: γ) := by
      refine ⟨?_, ?_⟩
      · exact (guardOk_pushdown _ _).trans (hγ ▸ hg)
      · rw [hi]; rfl
    exact ⟨_, q, c, .step ht hf hw, hacc⟩

/-! ### Completeness -/

/-- From `p` on the stack `β`, an accepting state is reachable: either above `β`, or after the
top of `β` is popped for the first time. -/
private def AccP (A : (pushdown Z).Automaton Γ Q) : Q → List Z → Prop
  | p, [] => AccR A p none
  | p, z :: β => AccR A p (some z) ∨ ∃ t ∈ A.trans, Summ A (some z) p t.src ∧
      t.instr = some .pop ∧ gOk t.guard (some z) = true ∧ AccP A t.dst β

private theorem accP_of_accR {p : Q} {β : List Z} (h : AccR A p β.head?) : AccP A p β := by
  cases β with
  | nil => exact h
  | cons z β => exact .inl h

private theorem accP_of_summ {p r : Q} {β : List Z} (hs : Summ A β.head? p r) (h : AccP A r β) :
    AccP A p β := by
  cases β with
  | nil => exact .summ hs h
  | cons z β =>
    rcases h with h | ⟨t, ht, hs', hi, hg, h⟩
    · exact .inl (.summ hs h)
    · exact .inr ⟨t, ht, hs.trans' hs', hi, hg, h⟩

private theorem accP_of_reaches {p q : Q} {β d : (pushdown Z).Config} {w : List Γ}
    (h : A.Reaches p β w q d) :
    A.accept q = true → AccP A p β := by
  induction h with
  | refl q c => exact fun hacc => accP_of_accR (.here hacc)
  | @step t c c' w q' c'' ht hf _ ih =>
    intro hacc
    obtain ⟨hg, hi⟩ := hf
    replace hg := (guardOk_pushdown _ _).symm.trans hg
    rcases hti : t.instr with _ | _ | _
    · rw [hti] at hi
      cases Option.some.inj hi
      exact accP_of_summ (.nop ht hti hg (.refl _ _)) (ih hacc)
    · rw [hti] at hi
      cases Option.some.inj hi
      rcases ih hacc with h | ⟨t', ht', hs, hi', hg', h⟩
      · exact accP_of_accR (.push ht hti hg h)
      · exact accP_of_summ (.nest ht hti hg hs ht' hi' hg' (.refl _ _)) h
    · rw [hti] at hi
      cases c with
      | nil => exact absurd hi (by simp [apply, pushdown])
      | cons z c =>
        cases Option.some.inj hi
        exact .inr ⟨t, ht, .refl _ _, hti, hg, ih hacc⟩

/-- An automaton with pushdown storage accepts nothing iff no accepting state is reachable from
the start state above the empty stack in the sense of `AccR`. -/
theorem accepts_eq_empty_iff_not_accR : A.accepts = ∅ ↔ ¬ AccR A A.start none := by
  rw [Set.eq_empty_iff_forall_notMem, not_iff_not.symm, not_not]
  simp only [not_forall, not_not]
  constructor
  · rintro ⟨w, q, c, hr, hacc⟩
    exact accP_of_reaches hr hacc
  · intro h
    obtain ⟨w, q, c, hr, hacc⟩ := h.exists_reaches [] rfl
    exact ⟨w, q, c, hr, hacc⟩

/-! ### Saturation -/

/-- Some transition of `A` satisfies `P`. -/
private def ExTrans (A : (pushdown Z).Automaton Γ Q) (P : (pushdown Z).Trans Γ Q → Prop) : Prop :=
  ∃ t ∈ A.trans, P t

private instance (P : (pushdown Z).Trans Γ Q → Prop) [DecidablePred P] :
    Decidable (ExTrans A P) :=
  Multiset.decidableExistsMultiset

instance : DecidableEq (pushdown Z).Instr := inferInstanceAs (DecidableEq (PDInstr Z))

variable [Fintype Z] [Fintype Q] [DecidableEq Q]

/-- One application of the rules of `Summ` to the triples in `X`. -/
private def SummRule (A : (pushdown Z).Automaton Γ Q) (X : Finset (Option Z × Q × Q)) :
    Option Z × Q × Q → Prop
  | (b, p, q) => p = q ∨
    ExTrans A (fun t => t.src = p ∧ t.instr = none ∧ gOk t.guard b = true ∧ (b, t.dst, q) ∈ X) ∨
    ExTrans A fun t => ExTrans A fun t' => ∃ z : Z, t.src = p ∧ t.instr = some (.push z) ∧
      gOk t.guard b = true ∧ (some z, t.dst, t'.src) ∈ X ∧ t'.instr = some .pop ∧
      gOk t'.guard (some z) = true ∧ (b, t'.dst, q) ∈ X

private instance (X : Finset (Option Z × Q × Q)) : DecidablePred (SummRule A X) :=
    fun (_, _, _) => by
  unfold SummRule
  have (t : (pushdown Z).Trans Γ Q) : Decidable (t.instr = none) := inferInstance
  have (t : (pushdown Z).Trans Γ Q) (z : Z) : Decidable (t.instr = some (.push z)) :=
    inferInstance
  have (t : (pushdown Z).Trans Γ Q) : Decidable (t.instr = some .pop) := inferInstance
  have (x : Option Z × Q × Q) : Decidable (x ∈ X) := inferInstance
  infer_instance

/-- The saturation step for `Summ`. -/
private def summStep (A : (pushdown Z).Automaton Γ Q) (X : Finset (Option Z × Q × Q)) :
    Finset (Option Z × Q × Q) :=
  X ∪ Finset.univ.filter (SummRule A X)

/-- The summaries of `A`, computed by saturation. -/
private def summSet (A : (pushdown Z).Automaton Γ Q) : Finset (Option Z × Q × Q) :=
  DFA.finsetClosure (summStep A) (Finset.univ : Finset (Option Z × Q × Q)).card ∅

private theorem summ_iff_mem (b : Option Z) (p q : Q) :
    Summ A b p q ↔ (b, p, q) ∈ summSet A := by
  rw [summSet, DFA.finsetClosure_eq_iterate, Finset.card_univ]
  refine (Cslib.ForMathlib.Finset.mem_iterate_card_iff (P := fun x => Summ A x.1 x.2.1 x.2.2)
    (fun _ => Finset.subset_union_left) ?_ ?_ (b, p, q)).symm
  · intro X hX x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hX x hx
    obtain ⟨b, p, q⟩ := x
    rcases (Finset.mem_filter.mp hx).2 with h | ⟨t, ht, rfl, hi, hg, hm⟩ |
      ⟨t, ht, t', ht', z, rfl, hi, hg, hm, hi', hg', hm'⟩
    · cases h
      exact .refl _ _
    · exact .nop ht hi hg (hX _ hm)
    · exact .nest ht hi hg (hX _ hm) ht' hi' hg' (hX _ hm')
  · rintro X hX ⟨b, p, q⟩ h
    dsimp only at h
    refine hX ?_
    have hm : ∀ {x}, SummRule A X x → x ∈ summStep A X := fun h =>
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    induction h with
    | refl b p => exact hm (Or.inl rfl)
    | nop ht hi hg _ ih => exact hm (Or.inr (Or.inl ⟨_, ht, rfl, hi, hg, hX ih⟩))
    | nest ht hi hg _ ht' hi' hg' _ ih ih' =>
      exact hm (Or.inr (Or.inr ⟨_, ht, _, ht', _, rfl, hi, hg, hX ih, hi', hg', hX ih'⟩))

/-- One application of the rules of `AccR` to the pairs in `X`, given the summaries `S`. -/
private def AccRule (A : (pushdown Z).Automaton Γ Q) (S : Finset (Option Z × Q × Q))
    (X : Finset (Q × Option Z)) (x : Q × Option Z) : Prop :=
  A.accept x.1 = true ∨ (∃ q, (x.2, x.1, q) ∈ S ∧ (q, x.2) ∈ X) ∨
    ExTrans A fun t => ∃ z : Z, t.src = x.1 ∧ t.instr = some (.push z) ∧
      gOk t.guard x.2 = true ∧ (t.dst, some z) ∈ X

private instance (S : Finset (Option Z × Q × Q)) (X : Finset (Q × Option Z)) :
    DecidablePred (AccRule A S X) := fun _ => by
  unfold AccRule
  infer_instance

/-- The saturation step for `AccR`. -/
private def accStep (A : (pushdown Z).Automaton Γ Q) (S : Finset (Option Z × Q × Q))
    (X : Finset (Q × Option Z)) : Finset (Q × Option Z) :=
  X ∪ Finset.univ.filter (AccRule A S X)

private theorem accR_iff_mem (p : Q) (b : Option Z) :
    AccR A p b ↔ (p, b) ∈ DFA.finsetClosure (accStep A (summSet A))
      (Finset.univ : Finset (Q × Option Z)).card ∅ := by
  rw [DFA.finsetClosure_eq_iterate, Finset.card_univ]
  refine (Cslib.ForMathlib.Finset.mem_iterate_card_iff (P := fun x => AccR A x.1 x.2)
    (fun _ => Finset.subset_union_left) ?_ ?_ (p, b)).symm
  · intro X hX x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hX x hx
    obtain ⟨p, b⟩ := x
    rcases (Finset.mem_filter.mp hx).2 with h | ⟨q, hs, hm⟩ | ⟨t, ht, z, rfl, hi, hg, hm⟩
    · exact .here h
    · exact .summ ((summ_iff_mem _ _ _).mpr hs) (hX _ hm)
    · exact .push ht hi hg (hX _ hm)
  · rintro X hX ⟨p, b⟩ h
    dsimp only at h
    refine hX ?_
    have hm : ∀ {x}, AccRule A (summSet A) X x → x ∈ accStep A (summSet A) X := fun h =>
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    induction h with
    | here h => exact hm (Or.inl h)
    | summ hs _ ih => exact hm (Or.inr (Or.inl ⟨_, (summ_iff_mem _ _ _).mp hs, hX ih⟩))
    | push ht hi hg _ ih => exact hm (Or.inr (Or.inr ⟨_, ht, _, rfl, hi, hg, hX ih⟩))

private instance (p : Q) (b : Option Z) : Decidable (AccR A p b) :=
  decidable_of_iff _ (accR_iff_mem p b).symm

end StorageType

/-- **[JurgensenKonstantinidis1997, p. 579]** The emptiness problem of the storage type pushdown
over a finite stack alphabet is decidable. The decision procedure (saturation of summaries) is
original. -/
def StorageType.emptinessDeciderPushdown (Z : Type) [Fintype Z] [DecidableEq Z] :
    (StorageType.pushdown Z).EmptinessDecider := fun A =>
  decidable_of_iff _ (StorageType.accepts_eq_empty_iff_not_accR (A := A)).symm

end Cslib.Language
