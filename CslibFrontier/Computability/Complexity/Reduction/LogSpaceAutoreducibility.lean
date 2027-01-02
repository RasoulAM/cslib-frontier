/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.LogSpaceBoundedTruthTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Logspace truth-table autoreducibility

Query-avoiding versions of the indexed logspace truth-table reductions: the count, generator,
evaluator, encodings and answer word are exactly those of `LogSpaceTruthTableReducible`.
Only active queries must avoid the input; unused indices are unrestricted. Since `encA` is
injective, avoidance of instances is equivalent to avoidance of their encoded words. Each variant
instantiates `Cslib.Complexity.TruthTableAutoreducibleBy` from
`CslibFrontier.Computability.Reduction.TruthTable`, whose lemmas give the forgetful maps,
zero-query `L` autoreductions, complement closure, and complement-reduction witnesses.

## Main definitions

* `Cslib.Complexity.LogSpaceTruthTableAutoreducible`: query-avoiding truth-table reduction.
* `Cslib.Complexity.LogSpaceKTruthTableAutoreducible`: at most `k` queries on every input.
* `Cslib.Complexity.LogSpaceBTTAutoreducible`: a constant bound independent of the input.
* `Cslib.Complexity.LogSpaceDTTAutoreducible`, `Cslib.Complexity.LogSpaceKDTTAutoreducible`:
  query-avoiding disjunctive truth-table reductions (unbounded and `k`-bounded).
* `Cslib.Complexity.LogSpaceCTTAutoreducible`, `Cslib.Complexity.LogSpaceKCTTAutoreducible`:
  query-avoiding conjunctive truth-table reductions (unbounded and `k`-bounded).

## Main results

* `Cslib.Complexity.LogSpaceTruthTableAutoreducible.compl`,
  `Cslib.Complexity.LogSpaceKTruthTableAutoreducible.compl`,
  `Cslib.Complexity.LogSpaceBTTAutoreducible.compl`: closure under complement.
* `Cslib.Complexity.LogSpaceKTruthTableAutoreducible.of_mem_L`,
  `Cslib.Complexity.LogSpaceBTTAutoreducible.of_mem_L`,
  `Cslib.Complexity.LogSpaceTruthTableAutoreducible.of_mem_L`: zero-query autoreductions for `L`.
* `Cslib.Complexity.logSpaceKTruthTableAutoreducible_one_of_complement_witness`,
  `Cslib.Complexity.LogSpaceReducible.logSpaceKTruthTableAutoreducible_one_of_compl`:
  query a complement-reduction witness and negate its answer.
* `Cslib.Complexity.LogSpaceComplete.logSpaceKTruthTableAutoreducible_one`:
  the many-one clause of Proposition 2.7 of [GlasserNguyenReitwiessnerSelmanWitek2013].

## Source mapping

The source is the expanded ECCC TR13-047 version dated 18 March 2013, Proposition 2.7(1),
printed page 5 (PDF index 4), with autoreducibility as in Definition 2.2, page 4.
For every encoded instance type, `C` is closed under set complement; completeness includes
membership and hardness for every encoded problem in `C`. On bit words with `encBits`, this
specializes to the paper's language setting. More generally the theorem retains the existing
library's explicit injective encodings. Count output uses `encUnary`, query inputs use
`encProd encA encUnary`, and evaluation uses `encProd encA encBits` with output `encBool`.
The inherited resource predicate is plain `ComputableInLogSpace`; the evaluator convention is
`L`, as documented in `LogSpaceTruthTable`. Here the evaluator just negates one bit, so no
unbounded truth-table evaluation claim is needed. The bound is **at most** one query, with a
witness asking exactly one on every input.

The proof is the paper's existing complement-reduction argument specialized to many-one
reductions, not a new proof idea. A witness for $A^c \le_m^L A$ satisfies
$x \notin A \leftrightarrow f(x) \in A$, which forces $f(x) \ne x$; negate the oracle answer.
Proposition 2.7(2,3), concerning bounded disjunctive/conjunctive completeness, is not proved
here. Neither the full paper nor an application to parity logspace is claimed.

## References

* [C. Glaßer, D. T. Nguyen, C. Reitwießner, A. L. Selman and M. Witek,
  *Autoreducibility of Complete Sets for Log-Space and Polynomial-Time Reductions*]
  [GlasserNguyenReitwiessnerSelmanWitek2013]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {encA : α ↪ List Bool} {A : Set α}

/-- A logspace truth-table reduction to the same set, with no active query equal to its input. -/
@[expose] def LogSpaceTruthTableAutoreducible (encA : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → α) (d : α × List Bool → Bool),
    ((ComputableInLogSpace r encA encUnary ∧
      ComputableInLogSpace q (encProd encA encUnary) encA ∧
      ComputableInLogSpace d (encProd encA encBits) encBool) ∧
      ∀ a i, i < r a → q (a, i) ≠ a) ∧
    ∀ a, a ∈ A ↔ d (a, truthTableAnswers (q ⁻¹' A) r a) = true

/-- A query-avoiding logspace truth-table reduction with at most `k` queries on each input. -/
@[expose] def LogSpaceKTruthTableAutoreducible (k : ℕ) (encA : α ↪ List Bool)
    (A : Set α) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → α) (d : α × List Bool → Bool),
    ((ComputableInLogSpace r encA encUnary ∧
      ComputableInLogSpace q (encProd encA encUnary) encA ∧
      ComputableInLogSpace d (encProd encA encBits) encBool ∧
      ∀ a, r a ≤ k) ∧
      ∀ a i, i < r a → q (a, i) ≠ a) ∧
    ∀ a, a ∈ A ↔ d (a, truthTableAnswers (q ⁻¹' A) r a) = true

/-- A query-avoiding logspace truth-table reduction with some constant query bound. -/
@[expose] def LogSpaceBTTAutoreducible (encA : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ k, LogSpaceKTruthTableAutoreducible k encA A

/-- A query-avoiding logspace disjunctive truth-table reduction of `A` to itself. -/
@[expose] def LogSpaceDTTAutoreducible (encA : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → α),
    ((ComputableInLogSpace r encA encUnary ∧
      ComputableInLogSpace q (encProd encA encUnary) encA) ∧
      ∀ a i, i < r a → q (a, i) ≠ a) ∧
    ∀ a, a ∈ A ↔ ∃ i < r a, q (a, i) ∈ A

/-- A query-avoiding logspace disjunctive truth-table reduction with at most `k` queries. -/
@[expose] def LogSpaceKDTTAutoreducible (k : ℕ) (encA : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → α),
    ((ComputableInLogSpace r encA encUnary ∧
      ComputableInLogSpace q (encProd encA encUnary) encA ∧
      ∀ a, r a ≤ k) ∧
      ∀ a i, i < r a → q (a, i) ≠ a) ∧
    ∀ a, a ∈ A ↔ ∃ i < r a, q (a, i) ∈ A

/-- A query-avoiding logspace conjunctive truth-table reduction of `A` to itself. -/
@[expose] def LogSpaceCTTAutoreducible (encA : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → α),
    ((ComputableInLogSpace r encA encUnary ∧
      ComputableInLogSpace q (encProd encA encUnary) encA) ∧
      ∀ a i, i < r a → q (a, i) ≠ a) ∧
    ∀ a, a ∈ A ↔ ∀ i < r a, q (a, i) ∈ A

/-- A query-avoiding logspace conjunctive truth-table reduction with at most `k` queries. -/
@[expose] def LogSpaceKCTTAutoreducible (k : ℕ) (encA : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → α),
    ((ComputableInLogSpace r encA encUnary ∧
      ComputableInLogSpace q (encProd encA encUnary) encA ∧
      ∀ a, r a ≤ k) ∧
      ∀ a i, i < r a → q (a, i) ≠ a) ∧
    ∀ a, a ∈ A ↔ ∀ i < r a, q (a, i) ∈ A

/-- Forgetting query avoidance gives an ordinary logspace truth-table reduction. -/
theorem LogSpaceTruthTableAutoreducible.logSpaceTruthTableReducible
    (h : LogSpaceTruthTableAutoreducible encA A) :
    LogSpaceTruthTableReducible encA encA A A :=
  TruthTableAutoreducibleBy.truthTableReducibleBy h

/-- Forgetting query avoidance preserves the query bound. -/
theorem LogSpaceKTruthTableAutoreducible.logSpaceKTruthTableReducible {k : ℕ}
    (h : LogSpaceKTruthTableAutoreducible k encA A) :
    LogSpaceKTruthTableReducible k encA encA A A :=
  TruthTableAutoreducibleBy.truthTableReducibleBy h

/-- Increasing the allowed number of queries preserves autoreducibility. -/
theorem LogSpaceKTruthTableAutoreducible.mono {k k' : ℕ}
    (h : LogSpaceKTruthTableAutoreducible k encA A) (hk : k ≤ k') :
    LogSpaceKTruthTableAutoreducible k' encA A :=
  TruthTableAutoreducibleBy.mono
    (fun _ _ _ ⟨hr, hq, hd, hrk⟩ => ⟨hr, hq, hd, fun a => (hrk a).trans hk⟩) h

/-- Negating the combiner and the answers it reads gives an autoreduction of the complement with
the same queries. -/
theorem LogSpaceTruthTableAutoreducible.compl
    (h : LogSpaceTruthTableAutoreducible encA A) :
    LogSpaceTruthTableAutoreducible encA Aᶜ :=
  TruthTableAutoreducibleBy.compl (fun _ _ _ ⟨hr, hq, hd⟩ => ⟨hr, hq, by fun_prop⟩) h

/-- Negating the combiner and the answers it reads gives a `k`-query autoreduction of the
complement with the same queries. -/
theorem LogSpaceKTruthTableAutoreducible.compl {k : ℕ}
    (h : LogSpaceKTruthTableAutoreducible k encA A) :
    LogSpaceKTruthTableAutoreducible k encA Aᶜ :=
  TruthTableAutoreducibleBy.compl (fun _ _ _ ⟨hr, hq, hd, hrk⟩ => ⟨hr, hq, by fun_prop, hrk⟩) h

/-- Bounded truth-table autoreducibility in logarithmic space is closed under complement. -/
theorem LogSpaceBTTAutoreducible.compl (h : LogSpaceBTTAutoreducible encA A) :
    LogSpaceBTTAutoreducible encA Aᶜ :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.compl⟩

/-- A fixed query bound witnesses bounded truth-table autoreducibility. -/
theorem LogSpaceKTruthTableAutoreducible.logSpaceBTTAutoreducible {k : ℕ}
    (h : LogSpaceKTruthTableAutoreducible k encA A) : LogSpaceBTTAutoreducible encA A :=
  ⟨k, h⟩

/-- Forgetting the constant bound gives truth-table autoreducibility, retaining avoidance. -/
theorem LogSpaceBTTAutoreducible.logSpaceTruthTableAutoreducible
    (h : LogSpaceBTTAutoreducible encA A) : LogSpaceTruthTableAutoreducible encA A :=
  let ⟨_, h⟩ := h
  TruthTableAutoreducibleBy.mono (fun _ _ _ ⟨hr, hq, hd, _⟩ => ⟨hr, hq, hd⟩) h

/-- A bounded autoreduction is an ordinary bounded reduction. -/
theorem LogSpaceBTTAutoreducible.logSpaceBTTReducible
    (h : LogSpaceBTTAutoreducible encA A) : LogSpaceBTTReducible encA encA A A :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.logSpaceKTruthTableReducible⟩

/-- Every problem in `L` is `k`-truth-table autoreducible via a zero-query reduction. -/
theorem LogSpaceKTruthTableAutoreducible.of_mem_L (k : ℕ) (hA : A ∈ L encA) :
    LogSpaceKTruthTableAutoreducible k encA A :=
  let ⟨g, hg, hAg⟩ := hA
  TruthTableAutoreducibleBy.of_decide hAg
    ⟨.const 0, by fun_prop, by fun_prop, fun _ => Nat.zero_le _⟩

/-- Every problem in `L` is bounded truth-table autoreducible. -/
theorem LogSpaceBTTAutoreducible.of_mem_L (hA : A ∈ L encA) :
    LogSpaceBTTAutoreducible encA A :=
  (LogSpaceKTruthTableAutoreducible.of_mem_L 0 hA).logSpaceBTTAutoreducible

/-- Every problem in `L` is truth-table autoreducible. -/
theorem LogSpaceTruthTableAutoreducible.of_mem_L (hA : A ∈ L encA) :
    LogSpaceTruthTableAutoreducible encA A :=
  (LogSpaceBTTAutoreducible.of_mem_L hA).logSpaceTruthTableAutoreducible

/-- A reduction from the complement suffices; query avoidance follows from its correctness. -/
theorem LogSpaceReducible.logSpaceKTruthTableAutoreducible_one_of_compl
    (h : LogSpaceReducible encA encA Aᶜ A) : LogSpaceKTruthTableAutoreducible 1 encA A :=
  ManyOneReducibleBy.truthTableAutoreducibleBy_of_compl
    (fun _ hf => ⟨.const 1, by fun_prop, by fun_prop, fun _ => le_rfl⟩) h

/-- The many-one case of the complement-reduction argument in
[GlasserNguyenReitwiessnerSelmanWitek2013], Proposition 2.7, page 5: a logspace witness reducing
`Aᶜ` to `A` cannot fix any input; query it and negate the answer. -/
theorem logSpaceKTruthTableAutoreducible_one_of_complement_witness {f : α → α}
    (hf : ComputableInLogSpace f encA encA) (hA : ∀ a, a ∉ A ↔ f a ∈ A) :
    LogSpaceKTruthTableAutoreducible 1 encA A :=
  LogSpaceReducible.logSpaceKTruthTableAutoreducible_one_of_compl ⟨f, hf, hA⟩

/-- Proposition 2.7(1) of the expanded ECCC version of
[GlasserNguyenReitwiessnerSelmanWitek2013], page 5: many-one complete sets of a complement-closed
class are one-query truth-table autoreducible in logspace. -/
theorem LogSpaceComplete.logSpaceKTruthTableAutoreducible_one
    {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    (h : LogSpaceComplete C encA A)
    (hcompl : ∀ {β : Type} (enc : β ↪ List Bool) (B : Set β), B ∈ C enc → Bᶜ ∈ C enc) :
    LogSpaceKTruthTableAutoreducible 1 encA A :=
  (h.2 encA Aᶜ (hcompl encA A h.1)).logSpaceKTruthTableAutoreducible_one_of_compl

/-! ### Disjunctive and conjunctive logspace autoreducibility -/

/-- Forgetting query avoidance gives an ordinary logspace disjunctive reduction. -/
theorem LogSpaceDTTAutoreducible.logSpaceDTTReducible
    (h : LogSpaceDTTAutoreducible encA A) : LogSpaceDTTReducible encA encA A A :=
  DTTAutoreducibleBy.dttReducibleBy h

/-- Forgetting query avoidance gives an ordinary bounded logspace disjunctive reduction. -/
theorem LogSpaceKDTTAutoreducible.logSpaceKDTTReducible {k : ℕ}
    (h : LogSpaceKDTTAutoreducible k encA A) : LogSpaceKDTTReducible k encA encA A A :=
  DTTAutoreducibleBy.dttReducibleBy h

/-- Forgetting query avoidance gives an ordinary logspace conjunctive reduction. -/
theorem LogSpaceCTTAutoreducible.logSpaceCTTReducible
    (h : LogSpaceCTTAutoreducible encA A) : LogSpaceCTTReducible encA encA A A :=
  CTTAutoreducibleBy.cttReducibleBy h

/-- Forgetting query avoidance gives an ordinary bounded logspace conjunctive reduction. -/
theorem LogSpaceKCTTAutoreducible.logSpaceKCTTReducible {k : ℕ}
    (h : LogSpaceKCTTAutoreducible k encA A) : LogSpaceKCTTReducible k encA encA A A :=
  CTTAutoreducibleBy.cttReducibleBy h

/-- Increasing the query bound preserves disjunctive logspace autoreducibility. -/
theorem LogSpaceKDTTAutoreducible.mono {k k' : ℕ}
    (h : LogSpaceKDTTAutoreducible k encA A) (hk : k ≤ k') :
    LogSpaceKDTTAutoreducible k' encA A :=
  DTTAutoreducibleBy.mono (fun _ _ ⟨hr, hq, hrk⟩ => ⟨hr, hq, fun a => (hrk a).trans hk⟩) h

/-- Increasing the query bound preserves conjunctive logspace autoreducibility. -/
theorem LogSpaceKCTTAutoreducible.mono {k k' : ℕ}
    (h : LogSpaceKCTTAutoreducible k encA A) (hk : k ≤ k') :
    LogSpaceKCTTAutoreducible k' encA A :=
  CTTAutoreducibleBy.mono (fun _ _ ⟨hr, hq, hrk⟩ => ⟨hr, hq, fun a => (hrk a).trans hk⟩) h

/-- Forgetting the query bound gives unbounded disjunctive logspace autoreducibility. -/
theorem LogSpaceKDTTAutoreducible.logSpaceDTTAutoreducible {k : ℕ}
    (h : LogSpaceKDTTAutoreducible k encA A) : LogSpaceDTTAutoreducible encA A :=
  DTTAutoreducibleBy.mono (fun _ _ ⟨hr, hq, _⟩ => ⟨hr, hq⟩) h

/-- Forgetting the query bound gives unbounded conjunctive logspace autoreducibility. -/
theorem LogSpaceKCTTAutoreducible.logSpaceCTTAutoreducible {k : ℕ}
    (h : LogSpaceKCTTAutoreducible k encA A) : LogSpaceCTTAutoreducible encA A :=
  CTTAutoreducibleBy.mono (fun _ _ ⟨hr, hq, _⟩ => ⟨hr, hq⟩) h

/-- A disjunctive logspace autoreduction is a logspace truth-table autoreduction. -/
theorem LogSpaceDTTAutoreducible.logSpaceTruthTableAutoreducible
    (h : LogSpaceDTTAutoreducible encA A) : LogSpaceTruthTableAutoreducible encA A :=
  DTTAutoreducibleBy.truthTableAutoreducibleBy (fun _ _ ⟨hr, hq⟩ => ⟨hr, hq, by fun_prop⟩) h

/-- A conjunctive logspace autoreduction is a logspace truth-table autoreduction. -/
theorem LogSpaceCTTAutoreducible.logSpaceTruthTableAutoreducible
    (h : LogSpaceCTTAutoreducible encA A) : LogSpaceTruthTableAutoreducible encA A :=
  CTTAutoreducibleBy.truthTableAutoreducibleBy (fun _ _ ⟨hr, hq⟩ => ⟨hr, hq, by fun_prop⟩) h

/-- A `k`-bounded disjunctive logspace autoreduction is a `k`-truth-table autoreduction. -/
theorem LogSpaceKDTTAutoreducible.logSpaceKTruthTableAutoreducible {k : ℕ}
    (h : LogSpaceKDTTAutoreducible k encA A) : LogSpaceKTruthTableAutoreducible k encA A :=
  DTTAutoreducibleBy.truthTableAutoreducibleBy
    (fun _ _ ⟨hr, hq, hk⟩ => ⟨hr, hq, by fun_prop, hk⟩) h

/-- A `k`-bounded conjunctive logspace autoreduction is a `k`-truth-table autoreduction. -/
theorem LogSpaceKCTTAutoreducible.logSpaceKTruthTableAutoreducible {k : ℕ}
    (h : LogSpaceKCTTAutoreducible k encA A) : LogSpaceKTruthTableAutoreducible k encA A :=
  CTTAutoreducibleBy.truthTableAutoreducibleBy
    (fun _ _ ⟨hr, hq, hk⟩ => ⟨hr, hq, by fun_prop, hk⟩) h

/-- De Morgan duality between disjunctive and conjunctive logspace autoreducibility. -/
theorem logSpaceDTTAutoreducible_iff_logSpaceCTTAutoreducible_compl :
    LogSpaceDTTAutoreducible encA A ↔ LogSpaceCTTAutoreducible encA Aᶜ :=
  dttAutoreducibleBy_iff_cttAutoreducibleBy_compl

/-- De Morgan duality between `k`-bounded disjunctive and conjunctive logspace autoreducibility. -/
theorem logSpaceKDTTAutoreducible_iff_logSpaceKCTTAutoreducible_compl {k : ℕ} :
    LogSpaceKDTTAutoreducible k encA A ↔ LogSpaceKCTTAutoreducible k encA Aᶜ :=
  dttAutoreducibleBy_iff_cttAutoreducibleBy_compl

/-- A singleton set is never pure-OR logspace disjunctively autoreducible: on its sole element,
every query distinct from the input lies outside the set. -/
theorem not_logSpaceDTTAutoreducible_singleton (a₀ : α) :
    ¬ LogSpaceDTTAutoreducible encA {a₀} := by
  rintro ⟨r, q, ⟨-, hne⟩, hA⟩
  obtain ⟨i, hi, hmem⟩ := (hA a₀).mp (Set.mem_singleton_self a₀)
  exact hne a₀ i hi (Set.mem_singleton_iff.mp hmem)

/-- A co-singleton set is never pure-AND logspace conjunctively autoreducible. -/
theorem not_logSpaceCTTAutoreducible_compl_singleton (a₀ : α) :
    ¬ LogSpaceCTTAutoreducible encA {a₀}ᶜ :=
  fun h => not_logSpaceDTTAutoreducible_singleton (encA := encA) a₀
    (logSpaceDTTAutoreducible_iff_logSpaceCTTAutoreducible_compl.mpr h)

end Cslib.Complexity
