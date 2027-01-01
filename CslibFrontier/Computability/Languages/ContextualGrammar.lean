/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.WordRewrite
public import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Set.Finite.Basic

/-!
# Marcus contextual grammars

A Marcus contextual grammar generates a language over an alphabet `T` without nonterminal symbols:
starting from a finite list of axiom words, each derivation step selects a word matching a rule's
selector language and adjoins a context pair `(left, right)` around it, following the general
framework of Marcus contextual grammars ([Ehrenfeucht, Păun and
Rozenberg][EhrenfeuchtPaunRozenberg1997]; [Marcus][Marcus1997]).

A grammar is represented by its finite list of axioms and finite list of selector-context rules
(`ContextualRule`), unifying external and internal context insertion through the same underlying
rule step:

* **External derivation (`ContextualMode.external`):** a rule `r` with `u ∈ r.selector` transforms
  the whole word `u` into `r.context.adjoin u = r.context.left ++ u ++ r.context.right`.
* **Internal derivation (`ContextualMode.internal`):** the same external rule step is applied to
  any factor inside a word, directly reusing `Cslib.PostCorrespondence.Rewrites`.

Selector constraints are expressed uniformly by `ContextualGrammar.HasSelectorFamily F` for a
language family `F : Language T → Prop`, covering unrestricted choice (`F = (· = ⊤)`), finite
selection (`Set.Finite`), regular selection (`Language.IsRegular`), and arbitrary selection.

## Main definitions

* `Cslib.WordContext`: a pair `(left, right)` of words adjoined around a selected word.
* `Cslib.ContextualRule`: a selector language paired with a `WordContext`.
* `Cslib.ContextualMode`: `.external` vs `.internal` derivation mode.
* `Cslib.ContextualGrammar`: a contextual grammar with finite `axioms` and `rules`.
* `Cslib.ContextualGrammar.withoutChoice`: a contextual grammar with unrestricted choice (`⊤`).
* `Cslib.ContextualGrammar.HasSelectorFamily`: all rule selectors belong to a language family `F`.
* `Cslib.ContextualGrammar.ExternalStep`, `Cslib.ContextualGrammar.InternalStep`,
  `Cslib.ContextualGrammar.Step`, `Cslib.ContextualGrammar.Derives`,
  `Cslib.ContextualGrammar.language`: one-step and multi-step derivations and generated languages.
* `Cslib.IsContextualLanguage`: languages generated in a given mode with selectors in a family `F`.

## Main results

* `Cslib.ContextualGrammar.external_language_le_internal`: every externally generated word is
  also internally generated.
* `Cslib.ContextualGrammar.language_reverse`: reversing axioms, selectors, and contexts reverses
  the generated language in either mode.
* `Cslib.IsContextualLanguage.of_finite`: every finite language is a contextual language in either
  mode for any selector family.
* `Cslib.IsContextualLanguage.isContextFree_of_external_unrestricted`: every external contextual
  language with unrestricted choice is context-free.

## References

* [S. Marcus, *Contextual Grammars and Natural Languages*][Marcus1997]
* [A. Ehrenfeucht, G. Păun and G. Rozenberg, *Contextual Grammars and Formal
  Languages*][EhrenfeuchtPaunRozenberg1997]
-/

public section

namespace Cslib

/-- A context over an alphabet `T`: a pair of words adjoined to the left and right of a word. -/
structure WordContext (T : Type*) where
  /-- The word adjoined on the left. -/
  left : List T
  /-- The word adjoined on the right. -/
  right : List T
deriving DecidableEq, Repr

namespace WordContext

variable {T : Type*}

/-- Adjoin `c.left` on the left and `c.right` on the right of `x`. -/
@[expose] def adjoin (c : WordContext T) (x : List T) : List T :=
  c.left ++ x ++ c.right

/-- The reversed context `(c.right.reverse, c.left.reverse)`. -/
@[expose] def reverse (c : WordContext T) : WordContext T :=
  ⟨c.right.reverse, c.left.reverse⟩

@[simp] theorem reverse_reverse (c : WordContext T) : c.reverse.reverse = c := by
  cases c
  simp [reverse]

theorem reverse_adjoin (c : WordContext T) (x : List T) :
    (c.adjoin x).reverse = c.reverse.adjoin x.reverse := by
  simp [adjoin, reverse, List.append_assoc]

end WordContext

/-- A selector-context rule of a Marcus contextual grammar: when a word belongs to `selector`,
`context` may be adjoined around it. -/
structure ContextualRule (T : Type*) where
  /-- The selector language restricting which words may receive `context`. -/
  selector : Language T
  /-- The context adjoined around a selected word. -/
  context : WordContext T

namespace ContextualRule

variable {T : Type*}

/-- A rule with unrestricted choice (`selector = ⊤`). -/
@[expose] def unrestricted (c : WordContext T) : ContextualRule T :=
  ⟨⊤, c⟩

/-- Reverse both the selector language and the context of a rule. -/
@[expose] def reverse (r : ContextualRule T) : ContextualRule T :=
  ⟨r.selector.reverse, r.context.reverse⟩

@[simp] theorem reverse_reverse (r : ContextualRule T) : r.reverse.reverse = r := by
  cases r
  simp [reverse]

end ContextualRule

/-- Derivation mode of a contextual grammar: adjoining contexts externally around the whole word
or internally around a selected factor. -/
inductive ContextualMode
  /-- Adjoin contexts around the entire current word. -/
  | external
  /-- Adjoin contexts around a selected factor inside the current word. -/
  | internal
deriving DecidableEq, Repr

/-- A Marcus contextual grammar over an alphabet `T`, consisting of finitely many axiom words and
finitely many selector-context rules. -/
structure ContextualGrammar (T : Type*) where
  /-- The finite list of initial axiom words. -/
  axioms : List (List T)
  /-- The finite list of selector-context rules. -/
  rules : List (ContextualRule T)

namespace ContextualGrammar

variable {T : Type*} (G : ContextualGrammar T)

/-- A contextual grammar without choice: every context is applicable to every word (`⊤`). -/
@[expose] def withoutChoice (axioms : List (List T)) (contexts : List (WordContext T)) :
    ContextualGrammar T :=
  ⟨axioms, contexts.map ContextualRule.unrestricted⟩

/-- Every rule of `G` has its selector in the language family `F`. -/
@[expose] def HasSelectorFamily (F : Language T → Prop) : Prop :=
  ∀ r ∈ G.rules, F r.selector

/-- One external derivation step: a rule whose selector contains `u` adjoins its context around
the whole word `u`. -/
@[expose] def ExternalStep (u v : List T) : Prop :=
  ∃ r ∈ G.rules, u ∈ r.selector ∧ v = r.context.adjoin u

/-- One internal derivation step: an external step applied to a factor inside `u`, expressed via
`PostCorrespondence.Rewrites`. -/
@[expose] def InternalStep (u v : List T) : Prop :=
  PostCorrespondence.Rewrites (fun d => G.ExternalStep d.top d.bottom) u v

/-- One derivation step in mode `m`. -/
@[expose] def Step : ContextualMode → List T → List T → Prop
  | .external => G.ExternalStep
  | .internal => G.InternalStep

/-- Reflexive-transitive closure of `G.Step m`. -/
@[expose] def Derives (m : ContextualMode) : List T → List T → Prop :=
  Relation.ReflTransGen (G.Step m)

/-- The language generated by `G` in derivation mode `m`. -/
@[expose] def language (m : ContextualMode) : Language T :=
  {w | ∃ a ∈ G.axioms, G.Derives m a w}

/-- Reverse all axioms, selectors, and contexts of `G`. -/
@[expose] def reverse : ContextualGrammar T :=
  ⟨G.axioms.map List.reverse, G.rules.map ContextualRule.reverse⟩

theorem hasSelectorFamily_withoutChoice (axioms : List (List T))
    (contexts : List (WordContext T)) :
    (withoutChoice axioms contexts).HasSelectorFamily (· = ⊤) := by
  intro r hr
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
  rfl

theorem HasSelectorFamily.mono {G : ContextualGrammar T} {F₁ F₂ : Language T → Prop}
    (hsub : ∀ S, F₁ S → F₂ S) (hG : G.HasSelectorFamily F₁) : G.HasSelectorFamily F₂ :=
  fun r hr => hsub r.selector (hG r hr)

theorem HasSelectorFamily.reverse {G : ContextualGrammar T} {F : Language T → Prop}
    (hrev : ∀ S, F S → F S.reverse) (hG : G.HasSelectorFamily F) :
    G.reverse.HasSelectorFamily F := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  exact hrev r'.selector (hG r' hr')

/-- Explicit factor-insertion characterization of an internal derivation step. -/
theorem internalStep_iff {u v : List T} :
    G.InternalStep u v ↔
      ∃ p x s, u = p ++ x ++ s ∧ ∃ r ∈ G.rules, x ∈ r.selector ∧
        v = p ++ r.context.adjoin x ++ s := by
  constructor
  · rintro ⟨p, ⟨x, y⟩, s, ⟨r, hr, hx, hy⟩, rfl, rfl⟩
    dsimp only at hx hy
    subst hy
    exact ⟨p, x, s, rfl, r, hr, hx, rfl⟩
  · rintro ⟨p, x, s, rfl, r, hr, hx, rfl⟩
    exact ⟨p, ⟨x, r.context.adjoin x⟩, s, ⟨r, hr, hx, rfl⟩, rfl, rfl⟩

/-- Every external derivation step is also an internal derivation step (with empty prefix and
suffix). -/
theorem ExternalStep.internalStep {G : ContextualGrammar T} {u v : List T}
    (h : G.ExternalStep u v) : G.InternalStep u v :=
  ⟨[], ⟨u, v⟩, [], h, by simp, by simp⟩

/-- Every axiom word belongs to the generated language in either mode. -/
theorem mem_language_of_mem_axioms {m : ContextualMode} {a : List T} (ha : a ∈ G.axioms) :
    a ∈ G.language m :=
  ⟨a, ha, .refl⟩

/-- The generated language is closed under single derivation steps. -/
theorem mem_language_of_step {m : ContextualMode} {u v : List T}
    (hu : u ∈ G.language m) (hstep : G.Step m u v) : v ∈ G.language m := by
  obtain ⟨a, ha, hder⟩ := hu
  exact ⟨a, ha, hder.tail hstep⟩

/-- Induction principle for words in `G.language m`. -/
theorem language_ind {m : ContextualMode} {P : List T → Prop}
    (hax : ∀ a ∈ G.axioms, P a)
    (hstep : ∀ u v, u ∈ G.language m → G.Step m u v → P u → P v)
    {w : List T} (hw : w ∈ G.language m) : P w := by
  obtain ⟨a, ha, hder⟩ := hw
  induction hder with
  | refl => exact hax a ha
  | @tail u v hprev hs ih => exact hstep u v ⟨a, ha, hprev⟩ hs ih

/-- Context insertion never decreases word length. -/
theorem length_le_of_step {m : ContextualMode} {u v : List T} (h : G.Step m u v) :
    u.length ≤ v.length := by
  cases m with
  | external =>
    obtain ⟨r, -, -, rfl⟩ := h
    simp only [WordContext.adjoin, List.length_append]
    omega
  | internal =>
    obtain ⟨p, x, s, rfl, r, -, -, rfl⟩ := G.internalStep_iff.mp h
    simp only [WordContext.adjoin, List.length_append]
    omega

/-- Derivations never decrease word length. -/
theorem length_le_of_derives {m : ContextualMode} {u v : List T} (h : G.Derives m u v) :
    u.length ≤ v.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact ih.trans (G.length_le_of_step hs)

/-- Every externally generated word is also internally generated by the same grammar. -/
theorem external_language_le_internal : G.language .external ≤ G.language .internal := by
  rintro w ⟨a, ha, hder⟩
  exact ⟨a, ha,
    Relation.ReflTransGen.mono (fun _ _ (h : G.ExternalStep _ _) => h.internalStep) _ _ hder⟩

@[simp] theorem reverse_reverse : G.reverse.reverse = G := by
  cases G
  simp [reverse, Function.comp_def]

/-- One step of `G.reverse` corresponds to one step of `G` on the reversed words. -/
theorem step_reverse_iff {m : ContextualMode} {u v : List T} :
    G.reverse.Step m u v ↔ G.Step m u.reverse v.reverse := by
  cases m with
  | external =>
    constructor
    · rintro ⟨r, hr, hu, rfl⟩
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact ⟨r', hr', hu, by simp [ContextualRule.reverse, WordContext.reverse_adjoin]⟩
    · rintro ⟨r, hr, hu, hv⟩
      refine ⟨r.reverse, List.mem_map_of_mem hr, ?_, ?_⟩
      · simpa [ContextualRule.reverse] using hu
      · have hrev := congrArg List.reverse hv
        simpa [ContextualRule.reverse, WordContext.reverse_adjoin] using hrev
  | internal =>
    simp only [Step, internalStep_iff]
    constructor
    · rintro ⟨p, x, s, rfl, r, hr, hx, rfl⟩
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      refine ⟨s.reverse, x.reverse, p.reverse, ?_, r', hr', hx, ?_⟩
      · simp [List.append_assoc]
      · simp [ContextualRule.reverse, WordContext.reverse_adjoin, List.append_assoc]
    · rintro ⟨p, x, s, hu, r, hr, hx, hv⟩
      refine ⟨s.reverse, x.reverse, p.reverse, ?_, r.reverse, List.mem_map_of_mem hr, ?_, ?_⟩
      · have hrev := congrArg List.reverse hu
        simpa [List.append_assoc] using hrev
      · simpa [ContextualRule.reverse] using hx
      · have hrev := congrArg List.reverse hv
        simpa [ContextualRule.reverse, WordContext.reverse_adjoin, List.append_assoc] using hrev

/-- Reversing a contextual grammar reverses its generated language in either mode. -/
theorem language_reverse (m : ContextualMode) : G.reverse.language m = (G.language m).reverse := by
  ext w
  change (∃ a ∈ G.axioms.map List.reverse, G.reverse.Derives m a w) ↔
    ∃ a ∈ G.axioms, G.Derives m a w.reverse
  constructor
  · rintro ⟨a, ha, hder⟩
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    refine ⟨a₀, ha₀, ?_⟩
    have hlift : G.Derives m a₀.reverse.reverse w.reverse :=
      Relation.ReflTransGen.lift List.reverse (fun _ _ h => G.step_reverse_iff.mp h) _ _ hder
    simpa using hlift
  · rintro ⟨a, ha, hder⟩
    refine ⟨a.reverse, List.mem_map_of_mem ha, ?_⟩
    have hlift : G.reverse.Derives m a.reverse w.reverse.reverse :=
      Relation.ReflTransGen.lift List.reverse
        (fun x y h => G.step_reverse_iff.mpr (by simpa using h)) _ _ hder
    simpa using hlift

end ContextualGrammar

/-- A language is a contextual language in mode `m` with selector family `F` if some contextual
grammar with selectors in `F` generates it in mode `m`. -/
@[expose] def IsContextualLanguage {T : Type*} (m : ContextualMode) (F : Language T → Prop)
    (L : Language T) : Prop :=
  ∃ G : ContextualGrammar T, G.HasSelectorFamily F ∧ G.language m = L

namespace IsContextualLanguage

variable {T : Type*}

/-- Enlarging the allowed selector family preserves contextual languages. -/
theorem mono_family {m : ContextualMode} {F₁ F₂ : Language T → Prop} {L : Language T}
    (hsub : ∀ S, F₁ S → F₂ S) (hL : IsContextualLanguage m F₁ L) :
    IsContextualLanguage m F₂ L := by
  obtain ⟨G, hG, rfl⟩ := hL
  exact ⟨G, hG.mono hsub, rfl⟩

/-- If a selector family is closed under reversal, so is its contextual language class. -/
theorem reverse {m : ContextualMode} {F : Language T → Prop} {L : Language T}
    (hrev : ∀ S, F S → F S.reverse) (hL : IsContextualLanguage m F L) :
    IsContextualLanguage m F L.reverse := by
  obtain ⟨G, hG, rfl⟩ := hL
  exact ⟨G.reverse, hG.reverse hrev, G.language_reverse m⟩

/-- Every finite language is a contextual language in either mode for any selector family
(using no rules and taking the finite language itself as axioms). -/
theorem of_finite {m : ContextualMode} {F : Language T → Prop} {L : Language T}
    (hL : Set.Finite (α := List T) L) : IsContextualLanguage m F L := by
  classical
  obtain ⟨s, hs⟩ := Set.Finite.exists_finset_coe hL
  refine ⟨⟨s.toList, []⟩, fun _ hr => by simp at hr, Language.ext fun w => ?_⟩
  change (∃ a ∈ s.toList, Relation.ReflTransGen _ a w) ↔ w ∈ L
  rw [← hs]
  constructor
  · rintro ⟨a, ha, hder⟩
    cases hder with
    | refl => exact Finset.mem_toList.mp ha
    | tail _ hstep =>
      cases m with
      | external =>
        obtain ⟨_, hr, -⟩ := hstep
        simp at hr
      | internal =>
        obtain ⟨_, _, _, _, _, hr, -⟩ := (ContextualGrammar.internalStep_iff _).mp hstep
        simp at hr
  · intro hw
    exact ⟨w, Finset.mem_toList.mpr hw, .refl⟩

/-- Foundational containment property formalized directly in the contextual-grammar framework of
[Ehrenfeucht, Păun and Rozenberg][EhrenfeuchtPaunRozenberg1997] (stated as an intermediate
structural lemma without claiming a specific internal chapter theorem locator): every external
contextual language with unrestricted choice (`selector = ⊤`) is context-free, witnessed by a
single-nonterminal linear context-free grammar. -/
theorem isContextFree_of_external_unrestricted {L : Language T}
    (hL : IsContextualLanguage .external (· = ⊤) L) : L.IsContextFree := by
  classical
  obtain ⟨G, hG, rfl⟩ := hL
  let cfg : ContextFreeGrammar T :=
    ⟨Unit, (), (G.axioms.map fun a => ⟨(), a.map Symbol.terminal⟩).toFinset ∪
      (G.rules.map fun r => ⟨(), r.context.left.map Symbol.terminal ++
        [Symbol.nonterminal ()] ++ r.context.right.map Symbol.terminal⟩).toFinset⟩
  let evalSym : Symbol T Unit → Language T
    | .terminal t => {[t]}
    | .nonterminal _ => G.language .external
  let eval (u : List (Symbol T Unit)) : Language T := (u.map evalSym).prod
  have heval_term (x : List T) : eval (x.map Symbol.terminal) = {x} := by
    induction x with
    | nil => rfl
    | cons t xs ih =>
      change ({[t]} : Language T) * eval (xs.map Symbol.terminal) = {t :: xs}
      rw [ih, Language.mul_def]
      exact Set.image2_singleton
  refine ⟨cfg, Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hder
    have hsound {u v} (h : cfg.Derives u v) : eval v ≤ eval u := by
      induction h with
      | refl => exact le_rfl
      | tail _ hp ih =>
        obtain ⟨r, hr, hrw⟩ := hp
        obtain ⟨pre, suf, rfl, rfl⟩ := hrw.exists_parts
        have hrule : eval r.output ≤ G.language .external := by
          simp only [cfg, Finset.mem_union, List.mem_toFinset, List.mem_map] at hr
          rcases hr with ⟨a, ha, rfl⟩ | ⟨cr, hcr, rfl⟩
          · exact heval_term a ▸ Set.singleton_subset_iff.mpr (G.mem_language_of_mem_axioms ha)
          · simp only [eval, List.map_append, List.prod_append, List.map_singleton, List.prod_cons,
              List.prod_nil, mul_one, evalSym, heval_term]
            rintro _ ⟨_, ⟨_, rfl, x, hx, rfl⟩, _, rfl, rfl⟩
            exact G.mem_language_of_step hx ⟨cr, hcr, (hG cr hcr).symm ▸ trivial, rfl⟩
        refine le_trans ?_ ih
        simp only [eval, List.map_append, List.prod_append, List.map_singleton, List.prod_cons,
          List.prod_nil, mul_one, evalSym]
        exact Set.image2_subset (Set.image2_subset le_rfl hrule) le_rfl
    have hmem : w ∈ eval [Symbol.nonterminal ()] :=
      hsound hder (heval_term w ▸ Set.mem_singleton_self w)
    simpa [eval, evalSym] using hmem
  · intro hw
    refine G.language_ind (m := .external)
      (P := fun x => cfg.Derives [Symbol.nonterminal ()] (x.map Symbol.terminal))
      (fun a ha => Relation.ReflTransGen.single ⟨⟨(), a.map Symbol.terminal⟩,
        Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem ha)),
        ContextFreeRule.Rewrites.input_output⟩)
      (fun u v _ hstep ih => ?_) hw
    obtain ⟨cr, hcr, -, rfl⟩ := hstep
    refine Relation.ReflTransGen.head ⟨⟨(), cr.context.left.map Symbol.terminal ++
      [Symbol.nonterminal ()] ++ cr.context.right.map Symbol.terminal⟩,
      Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hcr)),
      ContextFreeRule.Rewrites.input_output⟩ ?_
    simpa [WordContext.adjoin, List.append_assoc] using
      (ih.append_left (cr.context.left.map Symbol.terminal)).append_right
        (cr.context.right.map Symbol.terminal)

end IsContextualLanguage

private example :
    [false, false, true, true] ∈
      (ContextualGrammar.withoutChoice [[false, true]] [⟨[false], [true]⟩]).language .external :=
  let G := ContextualGrammar.withoutChoice [[false, true]] [⟨[false], [true]⟩]
  G.mem_language_of_step (u := [false, true])
    (G.mem_language_of_mem_axioms (by simp [G, ContextualGrammar.withoutChoice]))
    ⟨ContextualRule.unrestricted ⟨[false], [true]⟩,
      by simp [G, ContextualGrammar.withoutChoice], trivial, rfl⟩

private example :
    [false, true, false, true] ∈
      (ContextualGrammar.withoutChoice [[false, true]] [⟨[false], [true]⟩]).language .internal :=
  let G := ContextualGrammar.withoutChoice [[false, true]] [⟨[false], [true]⟩]
  G.mem_language_of_step (u := [false, true])
    (G.mem_language_of_mem_axioms (by simp [G, ContextualGrammar.withoutChoice]))
    (G.internalStep_iff.mpr
      ⟨[false, true], [], [], by simp, ContextualRule.unrestricted ⟨[false], [true]⟩,
        by simp [G, ContextualGrammar.withoutChoice], trivial, rfl⟩)

private example :
    ¬ (⟨[[false]], [⟨{[true]}, ⟨[false], [false]⟩⟩]⟩ : ContextualGrammar Bool).ExternalStep
      [false] [false, false, false] := by
  rintro ⟨r, hr, hsel, -⟩
  simp only [List.mem_singleton] at hr
  subst hr
  have h : [false] = [true] := hsel
  simp at h

end Cslib
