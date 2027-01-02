/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BlumComplexity.Honesty

/-!
# Effective enumeration of honest partial functions

Fix a Blum measure over `Nat.Partrec.Code` and a computable bound `g`. A partial function is
`g`-honest if it has a program of cost at most `g n z` on all sufficiently large inputs `n`
where it returns `z`. The `g`-honest functions form the range of a computable list of programs
when read by their partial functions. The listed programs need not themselves satisfy that bound.

To enumerate the functions, try each program and each proposed cutoff for its exceptions.
On input `x`, inspect the computations at inputs from the cutoff through `x` for `x` units of
evaluator fuel. A returned value permits a bounded Blum-cost test; an unfinished computation
does not count as a violation. If a violation is ever detected, every sufficiently large input
is blocked, leaving a function of finite domain. If there is no violation beyond the cutoff,
the wrapper computes the original function and the original program witnesses its honesty.

## Main results

* `Cslib.BlumComplexity.BlumMeasure.exists_computable_enumeration_isHonest`: the extensional
  enumeration of `g`-honest partial functions.

## References

* [P. Odifreddi, *Classical Recursion Theory, Volume II*][Odifreddi1999], Exercise VII.2.14(b),
  printed p. 36 (author PDF p. 47), attributed there to Meyer and McCreight. The construction
  here uses a cutoff and bounded simulation rather than the hint's bounds on the number and
  cost of exceptions.
-/

public section

namespace Cslib.BlumComplexity.BlumMeasure

open Encodable Denumerable Filter
open Nat.Partrec (Code)
open Cslib.ForMathlib.Nat.Partrec.Code (exists_computable_eval_eq)

variable {Φ : BlumMeasure} {g : ℕ → ℕ → ℕ}

/-- At stage `x`, a computation at or beyond the proposed cutoff `B` has returned a value whose
Blum cost exceeds the bound. -/
private def Blocked (Φ : BlumMeasure) (g : ℕ → ℕ → ℕ) (c : Code) (B x : ℕ) : Prop :=
  ∃ n < x + 1, B ≤ n ∧ ∃ z ∈ Code.evaln x c n, ¬∃ m ∈ Φ.cost c n, m ≤ g n z

private theorem blocked_mono {c : Code} {B x y : ℕ} (hxy : x ≤ y)
    (hx : Blocked Φ g c B x) : Blocked Φ g c B y := by
  obtain ⟨n, hn, hB, z, hz, hcost⟩ := hx
  exact ⟨n, hn.trans_le (Nat.succ_le_succ hxy), hB, z, Code.evaln_mono hxy hz, hcost⟩

private theorem forall_not_blocked_iff {c : Code} {B : ℕ} :
    (∀ x, ¬Blocked Φ g c B x) ↔
      ∀ n ≥ B, ∀ z ∈ c.eval n, ∀ m ∈ Φ.cost c n, m ≤ g n z := by
  constructor
  · intro h n hn z hz m hm
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 hz
    by_contra! hcost
    refine h (max n k) ⟨n, Nat.lt_succ_of_le (le_max_left _ _), hn, z,
      Code.evaln_mono (le_max_right _ _) hk, ?_⟩
    rintro ⟨m', hm', hle⟩
    exact hcost.not_ge (Part.mem_unique hm' hm ▸ hle)
  · rintro h x ⟨n, _, hn, z, hz, hcost⟩
    have hz' := Code.evaln_complete.2 ⟨x, hz⟩
    obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 ((Φ.dom_cost_iff c n).2 (Part.dom_iff_mem.2 ⟨z, hz'⟩))
    exact hcost ⟨m, hm, h n hn z hz' m hm⟩

private theorem computablePred_blocked (hg : Computable₂ g) :
    ComputablePred fun (((c, B), x) : (Code × ℕ) × ℕ) => Blocked Φ g c B x := by
  have hc : Computable fun ((((c, _), _), _) : ((Code × ℕ) × ℕ) × ℕ) => c :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hB : Computable fun ((((_, B), _), _) : ((Code × ℕ) × ℕ) × ℕ) => B :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hx : Computable fun (((_, x), _) : ((Code × ℕ) × ℕ) × ℕ) => x :=
    Computable.snd.comp Computable.fst
  have heval : Computable fun ((((c, _), x), n) : ((Code × ℕ) × ℕ) × ℕ) =>
      Code.evaln x c n :=
    Code.primrec_evaln.to_comp.comp ((hx.pair hc).pair Computable.snd)
  have hcost : ComputablePred (Function.uncurry fun ((((c, _), _), n) : ((Code × ℕ) × ℕ) × ℕ) z =>
      ∃ m ∈ Φ.cost c n, m ≤ g n z) :=
    Φ.computablePred_cost_le.comp
      (((hc.comp Computable.fst).pair (Computable.snd.comp Computable.fst)).pair
        (hg.comp (Computable.snd.comp Computable.fst) Computable.snd))
  exact ForMathlib.ComputablePred.exists_lt
    (ForMathlib.ComputablePred.and (ComputablePred.nat_le hB Computable.snd)
      (ComputablePred.exists_mem_option hcost.not heval))
    (Computable.succ.comp Computable.snd)

/-- Compile the guarded evaluator uniformly in the candidate code and cutoff. -/
private theorem exists_computable_guardedEval (hg : Computable₂ g) :
    ∃ s : Code × ℕ → Code, Computable s ∧ ∀ c B x z,
      z ∈ (s (c, B)).eval x ↔ ¬Blocked Φ g c B x ∧ z ∈ c.eval x := by
  obtain ⟨blocked, hb, hbp⟩ := ComputablePred.computable_iff.1 (computablePred_blocked (Φ := Φ) hg)
  let F (a : Code × ℕ) (x : ℕ) : Part ℕ := cond (blocked (a, x)) Part.none (a.1.eval x)
  have hF : Partrec₂ F :=
    Partrec.cond hb Partrec.none
      (Code.eval_part.comp (Computable.fst.comp Computable.fst) Computable.snd)
  obtain ⟨s, hs, heval⟩ := exists_computable_eval_eq hF
  refine ⟨s, hs, fun c B x z => ?_⟩
  have hb' : Blocked Φ g c B x ↔ blocked ((c, B), x) = true :=
    (congrFun hbp ((c, B), x)).to_iff
  rw [heval]
  dsimp only [F]
  cases h : blocked ((c, B), x) <;> simp [hb', h]

private theorem guardedEval_eq {s : Code × ℕ → Code} {c : Code} {B : ℕ}
    (hs : ∀ x z, z ∈ (s (c, B)).eval x ↔ ¬Blocked Φ g c B x ∧ z ∈ c.eval x)
    (h : ∀ x, ¬Blocked Φ g c B x) : (s (c, B)).eval = c.eval :=
  funext fun x => Part.ext fun z => (hs x z).trans (and_iff_right (h x))

/-- The `g`-honest partial functions are recursively enumerable
[Odifreddi1999, Exercise VII.2.14(b)]. The computable map enumerates codes whose partial
functions are exactly the `g`-honest ones; it need not enumerate honesty witnesses. -/
theorem exists_computable_enumeration_isHonest (Φ : BlumMeasure) {g : ℕ → ℕ → ℕ}
    (hg : Computable₂ g) :
    ∃ h : ℕ → Code, Computable h ∧
      ∀ f : ℕ →. ℕ, (∃ e : ℕ, (h e).eval = f) ↔ Φ.IsHonest g f := by
  obtain ⟨s, hs, heval⟩ := exists_computable_guardedEval (Φ := Φ) hg
  refine ⟨s ∘ ofNat (Code × ℕ), hs.comp (Computable.ofNat _), fun f => ?_⟩
  constructor
  · rintro ⟨e, rfl⟩
    change Φ.IsHonest g (s (ofNat (Code × ℕ) e)).eval
    generalize ofNat (Code × ℕ) e = a
    obtain ⟨c, B⟩ := a
    by_cases h : ∃ x, Blocked Φ g c B x
    · obtain ⟨x, hx⟩ := h
      refine isHonest_iff.2 ⟨s (c, B), rfl, ?_⟩
      filter_upwards [eventually_ge_atTop x] with n hn z hz
      exact False.elim (((heval c B n z).1 hz).1 (blocked_mono hn hx))
    · have hnone : ∀ x, ¬Blocked Φ g c B x := not_exists.1 h
      rw [guardedEval_eq (heval c B) hnone]
      exact isHonest_iff.2 ⟨c, rfl, eventually_atTop.2 ⟨B, forall_not_blocked_iff.1 hnone⟩⟩
  · intro hf
    obtain ⟨c, rfl, hcost⟩ := isHonest_iff.1 hf
    obtain ⟨B, hB⟩ := eventually_atTop.1 hcost
    refine ⟨encode (c, B), ?_⟩
    change (s (ofNat (Code × ℕ) (encode (c, B)))).eval = c.eval
    rw [ofNat_encode]
    exact guardedEval_eq (heval c B) (forall_not_blocked_iff.2 hB)

end Cslib.BlumComplexity.BlumMeasure
