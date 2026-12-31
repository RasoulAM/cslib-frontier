/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BlumComplexity.Basic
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

## Conventions and scope

The source presents a measured family by a computable index map. Here the graph decider gives such
a presentation `s`: search for the unique output at each input, and compile this partial recursive
search uniformly in the family index. This preserves the functions, not the costs of their
original codes.

`exists_isHonest_of_measured` sums the costs of replacement programs `s e` for indices encoded by
numbers at most `x` that return `z` at `x`; the other terms are zero. A positive graph answer
guarantees that `s e` halts there. The first Blum axiom gives a cost and the second makes the
search for its exact value terminate. The source's hint takes the maximum of the same terms.
The sum bounds each term, so `s i` witnesses honesty once `x ≥ encode i`.

## Main definitions

* `Cslib.BlumComplexity.BlumMeasure.IsHonest`: `f` is `g`-honest.

## Main results

* `Cslib.BlumComplexity.BlumMeasure.exists_isHonest_of_measured`: for a measured family
  `φ_{h 0}, φ_{h 1}, …`, one computable `g` makes every member `g`-honest.
* `Cslib.BlumComplexity.BlumMeasure.honesty_theorem`: **the honesty theorem**. One computable `g`
  gives every `C_t` of a computable `t` a computable `g`-honest name `t'`, with `C_{t'} = C_t`.

## References

* [P. Odifreddi, *Classical Recursion Theory, Volume II*][Odifreddi1999]
* [M. Blum, *A machine-independent theory of the complexity of recursive functions*][Blum1967]
-/

public section

namespace Cslib.BlumComplexity.BlumMeasure

open Encodable Denumerable Filter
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

namespace Honesty

/-- The cost of program `h e` on `x` if its output there is `z`, and `0` otherwise. -/
private noncomputable def term (h : Code → Code) (e x z : ℕ) : ℕ :=
  @dite _ (z ∈ (h (ofNat Code e)).eval x) (Classical.dec _)
    (fun hz => (Φ.cost (h (ofNat Code e)) x).get
      ((Φ.dom_cost_iff _ x).2 (Part.dom_iff_mem.2 ⟨z, hz⟩))) fun _ => 0

private theorem term_mem {h : Code → Code} {e x z : ℕ} (hz : z ∈ (h (ofNat Code e)).eval x) :
    term Φ h e x z ∈ Φ.cost (h (ofNat Code e)) x := by
  simp only [term, hz, ↓reduceDIte]
  exact Part.get_mem _

private theorem computable_term {h : Code → Code} (hh : Computable h)
    (hgr : ComputablePred fun (e, x, z) => z ∈ (h e).eval x) :
    Computable fun q : ℕ × ℕ × ℕ => term Φ h q.1 q.2.1 q.2.2 := by
  obtain ⟨f, hf, hfp⟩ := ComputablePred.computable_iff.1
    (hgr.comp ((Computable.ofNat Code).comp Computable.fst |>.pair Computable.snd))
  refine (Partrec.cond hf
    (Φ.partrec_cost.comp (hh.comp ((Computable.ofNat Code).comp Computable.fst))
      (Computable.fst.comp Computable.snd))
    (Partrec.const' (Part.some 0))).of_eq_tot fun q => ?_
  have hq : q.2.2 ∈ (h (ofNat Code q.1)).eval q.2.1 ↔ f q = true := (congrFun hfp q).to_iff
  cases hfq : f q with
  | true => exact term_mem Φ (hq.2 hfq)
  | false => simp [term, mt hq.1 (by simp [hfq])]

/-- The bound `g x z = ∑_{e ≤ x} term h e x z`. -/
private noncomputable def bound (h : Code → Code) (x z : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (x + 1), term Φ h e x z

private theorem computable_bound {h : Code → Code} (hh : Computable h)
    (hgr : ComputablePred fun (e, x, z) => z ∈ (h e).eval x) :
    Computable₂ (bound Φ h) := by
  have ht := computable_term Φ hh hgr
  have hr : Computable fun q : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 0
      (fun e acc => acc + term Φ h e q.1 q.2) (q.1 + 1) :=
    Computable.nat_rec (Computable.succ.comp Computable.fst) (Computable.const 0)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (ht.comp ((Computable.fst.comp Computable.snd).pair
          ((Computable.fst.comp Computable.fst).pair
            (Computable.snd.comp Computable.fst))))).to₂
  refine Computable.to₂ (f := fun q : ℕ × ℕ => bound Φ h q.1 q.2) (hr.of_eq fun q => ?_)
  unfold bound
  induction q.1 + 1 with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

end Honesty

open Honesty

/-- Every member of a measured family is honest [Odifreddi1999, Exercise VII.2.14(a)]
(attributed there to [Blum1967]). If the graph predicate `z ∈ (h e).eval x` is computable uniformly
in `e`, `x` and `z`, then one computable `g` makes every partial function `(h e).eval` `g`-honest.
The input map `h` need not be computable: the proof obtains a computable map to extensionally
equivalent witnessing programs, whose costs need not agree with the costs of the original codes. -/
theorem exists_isHonest_of_measured {h : Code → Code}
    (hgr : ComputablePred fun (e, x, z) => z ∈ (h e).eval x) :
    ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ ∀ i : Code, Φ.IsHonest g (h i).eval := by
  have hpart : Partrec₂ fun e x => (h e).eval x :=
    ForMathlib.Partrec.of_computablePred_mem (f := fun q : Code × ℕ => (h q.1).eval q.2)
      (hgr.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd)))
  obtain ⟨s, hs, heval⟩ := exists_computable_eval_eq hpart
  have hgr' : ComputablePred fun (e, x, z) => z ∈ (s e).eval x := by
    refine hgr.of_eq fun ⟨e, x, z⟩ => ?_
    change z ∈ (h e).eval x ↔ z ∈ (s e).eval x
    rw [heval]
  refine ⟨bound Φ s, computable_bound Φ hs hgr', fun i => ⟨s i, funext (heval i), ?_⟩⟩
  filter_upwards [eventually_ge_atTop (encode i)] with n hn z hz m hm
  have hz' : z ∈ (s (ofNat Code (encode i))).eval n := by
    simpa only [ofNat_encode, heval] using hz
  have hterm := term_mem Φ hz'
  rw [ofNat_encode] at hterm
  rw [Part.mem_unique hm hterm]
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
  obtain ⟨h, -, hgr, hname⟩ := Φ.naming_theorem
  obtain ⟨g, hg, hhon⟩ := Φ.exists_isHonest_of_measured hgr
  refine ⟨g, hg, fun t ht => ?_⟩
  obtain ⟨i, hi⟩ := Code.exists_code.1 (Partrec.nat_iff.1 ht)
  obtain ⟨t', ht', hcls⟩ := hname i t fun n => hi ▸ Part.mem_some _
  have heval : (h i).eval = Part.some ∘ t' := funext fun n => Part.eq_some_iff.2 (ht' n)
  exact ⟨t', Partrec.nat_iff.2 (Code.exists_code.2 ⟨h i, heval⟩), heval ▸ hhon i, hcls⟩

end Cslib.BlumComplexity.BlumMeasure
