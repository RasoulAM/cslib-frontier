/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BlumComplexity.Basic
import CslibFrontier.Computability.BlumComplexity.BoundedEval
import CslibFrontier.Computability.BlumComplexity.Naming
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The honesty theorem

A partial function is *`g`-honest* [Odifreddi1999, Definition VII.2.13] when some program computes
exactly that partial function and, on all sufficiently large inputs `n` where `f n` is defined,
has cost at most `g n (f n)`. Every complexity class of a computable bound has a `g`-honest name,
with one computable `g` for all bounds. This file derives that from the naming theorem
(`CslibFrontier.Computability.BlumComplexity.Naming`) and the fact that the members of a measured
family are honest for one computable `g` [Odifreddi1999, Exercise VII.2.14(a)].
Each `g`-honest partial function has a computable graph [Odifreddi1999, Exercise VII.2.14(c)].
An effective presentation whose programs satisfy the bound on every defined input has a
uniformly computable graph [Odifreddi1999, Exercise VII.2.14(d)].

## Conventions and scope

The source presents a measured family by a computable map from natural numbers to programs.
Here the family consists of partial functions `f i`, indexed by a `Primcodable` type. The graph
decider supplies a program `s (encode i)` for each member: search for its unique output at each
input and compile that search uniformly. This preserves each member's domain and values.

`exists_isHonest_of_measured` sums the costs of programs `s e` for valid index codes `e ≤ x`
whose members return `z` at `x`; the other terms are zero. A positive graph answer
guarantees that `s e` halts there. The first Blum axiom gives a cost and the second makes the
search for its exact value terminate. The source's hint takes a maximum rather than a sum.
The sum bounds each term, so `s (encode i)` witnesses honesty once `x ≥ encode i`.

Exercises VII.2.14(c) and (d) (printed p. 36, author PDF p. 47) use a total computable `g`
as in Definition VII.2.13 (printed p. 35, PDF p. 46). Their hint refers to Exercise VII.2.10(b)
(printed p. 34, PDF p. 45), whose bounded test may use a different code with the same domain.
Here the code tested within cost `g x z` is also the code evaluated. The source permits any
acceptable numbering; here the numbering is `Nat.Partrec.Code`.

In (c) the code is a witness to an individual function's eventual bound.
A finite table records the exact optional answers below the cutoff, where the cost test need
not succeed. This decides the graph of one function, without computing exception tables
uniformly from indices or deciding the function's domain. In (d) the supplied codes satisfy
the bound everywhere, so the same test needs no exception tables and works uniformly on that
presentation, as in Definition VII.2.9 (printed p. 33, PDF p. 44).

## Main definitions

* `Cslib.BlumComplexity.BlumMeasure.IsHonest`: `f` is `g`-honest.

## Main results

* `Cslib.BlumComplexity.BlumMeasure.exists_isHonest_of_measured`: for a measured family
  of partial functions `f i`, one computable `g` makes every member `g`-honest.
* `Cslib.BlumComplexity.BlumMeasure.computablePred_graph_of_isHonest`: an honest partial function
  has a computable graph.
* `Cslib.BlumComplexity.BlumMeasure.computablePred_graph_of_cost_le`: a computable presentation
  with an everywhere cost bound on its programs has a uniformly computable graph.
* `Cslib.BlumComplexity.BlumMeasure.honesty_theorem`: **the honesty theorem**. One computable `g`
  gives every `C_t` of a computable `t` a computable `g`-honest name `t'`, with `C_{t'} = C_t`.

## References

* [P. Odifreddi, *Classical Recursion Theory, Volume II*][Odifreddi1999]
* [M. Blum, *A machine-independent theory of the complexity of recursive functions*][Blum1967]
-/

public section

namespace Cslib.BlumComplexity.BlumMeasure

open Encodable Filter
open Nat.Partrec (Code)
open Cslib.ForMathlib.Nat.Partrec.Code (exists_computable_eval_eq)

variable (Φ : BlumMeasure)

/-- A partial function `f` is **`g`-honest** [Odifreddi1999, Definition VII.2.13] if some program
has the same domain and values as `f`, and on all sufficiently large inputs `n` with a value
`z ∈ f n` its cost is at most `g n z`. Here the predicate accepts any total `g`; theorems impose
`Computable₂ g` where needed. -/
def IsHonest (g : ℕ → ℕ → ℕ) (f : ℕ →. ℕ) : Prop :=
  ∃ c : Code, c.eval = f ∧ ∀ᶠ n in atTop, ∀ z ∈ f n, ∀ m ∈ Φ.cost c n, m ≤ g n z

variable {Φ} in
theorem isHonest_iff {g : ℕ → ℕ → ℕ} {f : ℕ →. ℕ} :
    Φ.IsHonest g f ↔
      ∃ c : Code, c.eval = f ∧ ∀ᶠ n in atTop, ∀ z ∈ f n, ∀ m ∈ Φ.cost c n, m ≤ g n z :=
  Iff.rfl

variable {Φ} in
private theorem evalWithin_eq_some_iff_of_cost_le {c : Code} {x b z : ℕ}
    (hb : z ∈ c.eval x → ∀ m ∈ Φ.cost c x, m ≤ b) :
    Φ.evalWithin c x b = some z ↔ z ∈ c.eval x := by
  rw [evalWithin_eq_some_iff]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  have hd : (c.eval x).Dom := Part.dom_iff_mem.2 ⟨z, hz⟩
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 ((Φ.dom_cost_iff c x).2 hd)
  exact ⟨m, hm, hb hz m hm⟩

/-- Every `g`-honest partial function has a computable graph
[Odifreddi1999, Exercise VII.2.14(c)]. The bound `g` is total computable; the finite exceptional
prefix is recorded separately for each function. This decides whether `f x` has a specified
value, not whether `f x` is defined. -/
theorem computablePred_graph_of_isHonest {g : ℕ → ℕ → ℕ} {f : ℕ →. ℕ}
    (hg : Computable₂ g) (hf : Φ.IsHonest g f) :
    ComputablePred fun q : ℕ × ℕ => q.2 ∈ f q.1 := by
  classical
  obtain ⟨c, hc, he⟩ := hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let table : List (Option ℕ) := (List.range N).map fun n => (f n).toOption
  have htable : Computable fun q : ℕ × ℕ => table[q.1]? :=
    (Primrec.list_getElem?₁ table).to_comp.comp Computable.fst
  have hcut : ComputablePred fun q : ℕ × ℕ => q.1 < N :=
    ComputablePred.nat_lt Computable.fst (Computable.const N)
  have htail : Computable fun q : ℕ × ℕ => Φ.evalWithin c q.1 (g q.1 q.2) :=
    Φ.computable_evalWithin (Computable.const c) Computable.fst hg
  have hsome : Computable fun q : ℕ × ℕ => some q.2 :=
    Primrec.option_some.to_comp.comp Computable.snd
  refine (ComputablePred.eq
    (Computable.cond hcut.decide (Computable.option_getD htable (Computable.const none)) htail)
    hsome).of_eq ?_
  rintro ⟨n, z⟩
  change cond (decide (n < N)) (table[n]?.getD none) (Φ.evalWithin c n (g n z)) = some z ↔
    z ∈ f n
  rw [Bool.cond_decide]
  by_cases hn : n < N
  · simp only [ite_eq_left hn, table, List.getElem?_map, List.getElem?_range hn, Option.map_some,
      Option.getD_some, Part.toOption_eq_some_iff]
  · rw [ite_eq_right hn, ← hc]
    exact evalWithin_eq_some_iff_of_cost_le fun hz => hN n (Nat.le_of_not_gt hn) z (hc ▸ hz)

/-- An effective presentation with an everywhere cost bound is measured
[Odifreddi1999, Exercise VII.2.14(d)]. One decider tests the graph uniformly in `e`, `x` and `z`
for the supplied programs `h e` in `Nat.Partrec.Code`. The total computable budget `g x z`
must cover the cost of those programs whenever they return `z` at `x`. -/
theorem computablePred_graph_of_cost_le {h : ℕ → Code} {g : ℕ → ℕ → ℕ}
    (hh : Computable h) (hg : Computable₂ g)
    (hcost : ∀ e x, ∀ z ∈ (h e).eval x, ∀ m ∈ Φ.cost (h e) x, m ≤ g x z) :
    ComputablePred fun (e, x, z) => z ∈ (h e).eval x := by
  have hx : Computable fun q : ℕ × ℕ × ℕ => q.2.1 :=
    Computable.fst.comp Computable.snd
  have hz : Computable fun q : ℕ × ℕ × ℕ => q.2.2 :=
    Computable.snd.comp Computable.snd
  have heval := Φ.computable_evalWithin (hh.comp Computable.fst) hx (hg.comp hx hz)
  refine (ComputablePred.eq heval (Primrec.option_some.to_comp.comp hz)).of_eq ?_
  rintro ⟨e, x, z⟩
  exact evalWithin_eq_some_iff_of_cost_le (hcost e x z)

namespace Honesty

/-- The cost of program `s e` on `x` if its output there is `z`, and `0` otherwise. -/
private noncomputable def term (s : ℕ → Code) (e x z : ℕ) : ℕ :=
  @dite _ (z ∈ (s e).eval x) (Classical.dec _)
    (fun hz => (Φ.cost (s e) x).get ((Φ.dom_cost_iff _ x).2 (Part.dom_iff_mem.2 ⟨z, hz⟩)))
    fun _ => 0

private theorem term_mem {s : ℕ → Code} {e x z : ℕ} (hz : z ∈ (s e).eval x) :
    term Φ s e x z ∈ Φ.cost (s e) x := by
  simp only [term, hz, ↓reduceDIte]
  exact Part.get_mem _

private theorem computable_term {s : ℕ → Code} (hs : Computable s)
    (hgr : ComputablePred fun (e, x, z) => z ∈ (s e).eval x) :
    Computable fun q : ℕ × ℕ × ℕ => term Φ s q.1 q.2.1 q.2.2 := by
  obtain ⟨f, hf, hfp⟩ := ComputablePred.computable_iff.1 hgr
  refine (Partrec.cond hf
    (Φ.partrec_cost.comp (hs.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Partrec.const' (Part.some 0))).of_eq_tot fun q => ?_
  have hq : q.2.2 ∈ (s q.1).eval q.2.1 ↔ f q = true := (congrFun hfp q).to_iff
  cases hfq : f q with
  | true => exact term_mem Φ (hq.2 hfq)
  | false => simp [term, mt hq.1 (by simp [hfq])]

/-- The bound `g x z = ∑_{e ≤ x} term s e x z`. -/
private noncomputable def bound (s : ℕ → Code) (x z : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (x + 1), term Φ s e x z

private theorem computable_bound {s : ℕ → Code} (hs : Computable s)
    (hgr : ComputablePred fun (e, x, z) => z ∈ (s e).eval x) :
    Computable₂ (bound Φ s) := by
  have ht := computable_term Φ hs hgr
  have hr : Computable fun q : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 0
      (fun e acc => acc + term Φ s e q.1 q.2) (q.1 + 1) :=
    Computable.nat_rec (Computable.succ.comp Computable.fst) (Computable.const 0)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (ht.comp ((Computable.fst.comp Computable.snd).pair
          ((Computable.fst.comp Computable.fst).pair
            (Computable.snd.comp Computable.fst))))).to₂
  refine Computable.to₂ (f := fun q : ℕ × ℕ => bound Φ s q.1 q.2) (hr.of_eq fun q => ?_)
  unfold bound
  induction q.1 + 1 with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

end Honesty

open Honesty

/-- Every member of a measured family is honest [Odifreddi1999, Exercise VII.2.14(a)]
(attributed there to [Blum1967]). If the graph predicate `z ∈ f i x` is computable uniformly in
`i`, `x` and `z`, one computable `g` makes every partial function `f i` `g`-honest. The proof
recovers witnessing programs from the graph; the cutoff may depend on `i`. -/
theorem exists_isHonest_of_measured {ι : Type*} [Primcodable ι] {f : ι → ℕ →. ℕ}
    (hgr : ComputablePred fun (i, x, z) => z ∈ f i x) :
    ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ ∀ i : ι, Φ.IsHonest g (f i) := by
  let F (e x : ℕ) : Part ℕ := (decode₂ ι e).elim Part.none (f · x)
  have hmem (q : ℕ × ℕ × ℕ) :
      q.2.2 ∈ F q.1 q.2.1 ↔ ∃ i ∈ decode₂ ι q.1, q.2.2 ∈ f i q.2.1 := by
    cases hd : decode₂ ι q.1 <;> simp [F, hd]
  have hgraph : ComputablePred fun (e, x, z) => z ∈ F e x :=
    (ComputablePred.exists_mem_option (p := fun (q : ℕ × ℕ × ℕ) i => q.2.2 ∈ f i q.2.1)
      (hgr.comp (Computable.snd.pair (Computable.snd.comp Computable.fst)))
      (Primrec.decode₂.to_comp.comp Computable.fst)).of_eq fun q => (hmem q).symm
  have hpart : Partrec₂ F :=
    ForMathlib.Partrec.of_computablePred_mem (f := fun q : ℕ × ℕ => F q.1 q.2)
      (hgraph.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd)))
  obtain ⟨s, hs, heval⟩ := exists_computable_eval_eq hpart
  have hgr' : ComputablePred fun (e, x, z) => z ∈ (s e).eval x :=
    hgraph.of_eq fun ⟨e, x, z⟩ => by
      change z ∈ F e x ↔ z ∈ (s e).eval x
      rw [heval]
  refine ⟨bound Φ s, computable_bound Φ hs hgr', fun i => ?_⟩
  have hw : (s (encode i)).eval = f i := funext fun x => by
    rw [heval]
    simp [F, decode₂_encode]
  refine ⟨s (encode i), hw, ?_⟩
  filter_upwards [eventually_ge_atTop (encode i)] with n hn z hz m hm
  rw [Part.mem_unique hm (term_mem Φ (hw.symm ▸ hz))]
  exact Finset.single_le_sum (f := fun e => term Φ s e n z) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

/-- **The honesty theorem.** There is one computable `g` such that every complexity class `C_t` of
a computable bound `t` has a `g`-honest name `t'`: `C_{t'} = C_t`. This combines the naming
theorem [Odifreddi1999, Theorem VII.3.6] with [Odifreddi1999, Exercise VII.2.14(a)]. -/
theorem honesty_theorem :
    ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧
      ∀ t : ℕ → ℕ, Computable t →
        ∃ t' : ℕ → ℕ, Computable t' ∧ Φ.IsHonest g (Part.some ∘ t') ∧
          Φ.complexityClass t' = Φ.complexityClass t := by
  obtain ⟨g, hg, hhon⟩ := Φ.exists_isHonest_of_measured Φ.computablePred_mem_name
  refine ⟨g, hg, fun t ht => ?_⟩
  obtain ⟨i, hi⟩ := Code.exists_code.1 (Partrec.nat_iff.1 ht)
  have hi' (n : ℕ) : t n ∈ i.eval n := hi ▸ Part.mem_some _
  obtain ⟨t', ht'⟩ := Φ.exists_name_total hi'
  have heval : Φ.name i = Part.some ∘ t' := funext fun n => Part.eq_some_iff.2 (ht' n)
  exact ⟨t', (Φ.partrec_name.comp (Computable.const i) Computable.id).of_eq_tot ht',
    heval ▸ hhon i, complexityClass_name hi' ht'⟩

end Cslib.BlumComplexity.BlumMeasure
