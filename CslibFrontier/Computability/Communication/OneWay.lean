/-
Copyright (c) 2026 Johannes Bausch, Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.RandomizedCost
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF

/-!
# One-way classical communication protocols, Yao's minimax principle, and amplification

In a deterministic *one-way* Alice-to-Bob communication protocol (`OneWayProtocol X Y Z`), Alice
computes a `bits`-bit message `send x : BitString bits` from her input `x : X` and sends it to Bob,
who outputs `decide (send x) y : Z` locally with no return communication
[KushilevitzNisan1997, Section 4.2].

A *public-coin one-way* protocol (`OneWayPublicCoin X Y Z`) is a distribution
`PMF (OneWayProtocol X Y Z)` over deterministic one-way protocols, instantiating
`Cslib.RandomizedCost` (`OneWayProtocol.randomizedCost`). From `Cslib.RandomizedCost` this module
inherits:

* **Distributional and worst-case complexity:** `OneWayProtocol.distributionalComplexity` and
  `OneWayPublicCoin.ecomplexity` / `OneWayPublicCoin.ecomplexityFun` in `ℕ∞`.
* **Yao's minimax principle** [Yao1977]: on finite inputs with nonempty outputs, worst-case
  public-coin one-way communication complexity equals the supremum of distributional one-way
  communication complexities (`OneWayPublicCoin.ecomplexity_eq_iSup_distributionalComplexity`).
* **Majority error amplification:** running `2 * r` independent draws in parallel
  (`OneWayProtocol.runAll`) reduces worst-case Boolean error `ε ≤ 1 / 2` to `(4 * ε * (1 - ε)) ^ r`
  at `2 * r` times the communication cost (`OneWayPublicCoin.ecomplexityFun_le_two_mul_mul`).

## Main definitions

* `Cslib.Communication.OneWayProtocol`, `Cslib.Communication.OneWayProtocol.run`,
  `Cslib.Communication.OneWayProtocol.randomizedCost`,
  `Cslib.Communication.OneWayProtocol.distributionalError`,
  `Cslib.Communication.OneWayProtocol.distributionalComplexity`: deterministic one-way protocols
  and distributional complexity.
* `Cslib.Communication.OneWayPublicCoin`, `Cslib.Communication.OneWayPublicCoin.cost`,
  `Cslib.Communication.OneWayPublicCoin.errorProb`, `Cslib.Communication.OneWayPublicCoin.Solves`,
  `Cslib.Communication.OneWayPublicCoin.ecomplexity`,
  `Cslib.Communication.OneWayPublicCoin.ecomplexityFun`: public-coin one-way protocols and
  complexity.
* `Cslib.Communication.OneWayProtocol.runAll`: parallel composition of `k` one-way Boolean
  protocols followed by a local combining function.

## Main results

* `Cslib.Communication.OneWayPublicCoin.Solves.exists_distributionalError_le`,
  `Cslib.Communication.OneWayPublicCoin.distributionalComplexity_le_ecomplexity`: Yao's averaging
  principle for one-way protocols.
* `Cslib.Communication.OneWayPublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le`,
  `Cslib.Communication.OneWayPublicCoin.ecomplexity_eq_iSup_distributionalComplexity`: Yao's
  minimax principle for one-way protocols.
* `Cslib.Communication.OneWayPublicCoin.ecomplexityFun_le_two_mul_mul`: majority error
  amplification for public-coin one-way protocols.

## References

* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

public section

namespace Cslib.Communication

open Cslib.Probability

/-- A deterministic **one-way** Alice-to-Bob communication protocol sending `bits` bits: Alice
computes `send x : BitString bits` from her input `x`, and Bob computes the output
`decide (send x) y : Z` locally with no return communication
[KushilevitzNisan1997, Section 4.2]. -/
structure OneWayProtocol (X Y Z : Type*) where
  /-- Number of bits sent from Alice to Bob. -/
  bits : ℕ
  /-- Alice's message function. -/
  send : X → BitString bits
  /-- Bob's local output function. -/
  decide : BitString bits → Y → Z

namespace OneWayProtocol

variable {X Y Z : Type*}

/-- Output of a deterministic one-way protocol on inputs `(x, y)`. -/
@[expose] def run (P : OneWayProtocol X Y Z) (x : X) (y : Y) : Z :=
  P.decide (P.send x) y

/-- Deterministic one-way protocols as a canonical `Cslib.RandomizedCost` model on `X × Y`. -/
@[expose] def randomizedCost (X Y Z : Type*) : RandomizedCost (OneWayProtocol X Y Z) (X × Y) Z where
  eval P q := P.run q.fst q.snd
  cost := OneWayProtocol.bits

/-- Distributional error of a deterministic one-way protocol under input distribution `ν`. -/
@[expose] noncomputable def distributionalError (P : OneWayProtocol X Y Z) (ν : PMF (X × Y))
    (R : X → Y → Z → Prop) : ℝ :=
  (randomizedCost X Y Z).distributionalError P ν (fun q z => R q.fst q.snd z)

/-- Distributional one-way communication complexity `D^{→,ν}_ε(R)` of `R` under `ν`: the least
message length of a deterministic one-way protocol erring with probability at most `ε` under `ν`,
or `⊤` if none exists. -/
@[expose] noncomputable def distributionalComplexity (ε : ℝ) (R : X → Y → Z → Prop)
    (ν : PMF (X × Y)) : ℕ∞ :=
  (randomizedCost X Y Z).distributionalComplexity ε (fun q z => R q.fst q.snd z) ν

variable {P : OneWayProtocol X Y Z} {ε : ℝ} {R : X → Y → Z → Prop} {ν : PMF (X × Y)}

theorem distributionalComplexity_le_bits (hP : P.distributionalError ν R ≤ ε) :
    distributionalComplexity ε R ν ≤ P.bits :=
  RandomizedCost.distributionalComplexity_le_cost hP

theorem le_distributionalComplexity_iff {k : ℕ∞} :
    k ≤ distributionalComplexity ε R ν ↔
      ∀ P : OneWayProtocol X Y Z, P.distributionalError ν R ≤ ε → k ≤ P.bits :=
  RandomizedCost.le_distributionalComplexity_iff

theorem distributionalComplexity_le_iff {k : ℕ} :
    distributionalComplexity ε R ν ≤ k ↔
      ∃ P : OneWayProtocol X Y Z, P.distributionalError ν R ≤ ε ∧ P.bits ≤ k :=
  RandomizedCost.distributionalComplexity_le_iff

/-- Precompose Alice's input with `a` and Bob's input with `b`. -/
@[expose] def comap {X' Y' : Type*} (a : X' → X) (b : Y' → Y) (P : OneWayProtocol X Y Z) :
    OneWayProtocol X' Y' Z where
  bits := P.bits
  send x' := P.send (a x')
  decide m y' := P.decide m (b y')

@[simp] theorem run_comap {X' Y' : Type*} (a : X' → X) (b : Y' → Y) (P : OneWayProtocol X Y Z)
    (x' : X') (y' : Y') : (P.comap a b).run x' y' = P.run (a x') (b y') :=
  rfl

/-- Concatenate the messages of `k` one-way protocols and have Bob return the tuple of outputs. -/
private def runTuple : {k : ℕ} → (Fin k → OneWayProtocol X Y Z) → OneWayProtocol X Y (Fin k → Z)
  | 0, _ => ⟨0, fun _ => Fin.elim0, fun _ _ => Fin.elim0⟩
  | _ + 1, Ps =>
    let tail := runTuple (Fin.tail Ps)
    ⟨(Ps 0).bits + tail.bits,
      fun x => Fin.append ((Ps 0).send x) (tail.send x),
      fun m y =>
        Fin.cons
          ((Ps 0).decide (fun i => m (Fin.castAdd tail.bits i)) y)
          (tail.decide (fun j => m (Fin.natAdd (Ps 0).bits j)) y)⟩

private theorem run_runTuple :
    ∀ {k : ℕ} (Ps : Fin k → OneWayProtocol X Y Z) (x : X) (y : Y),
      (runTuple Ps).run x y = fun i => (Ps i).run x y
  | 0, _, _, _ => funext fun i => i.elim0
  | _ + 1, Ps, x, y => by
    have hhead : (fun i : Fin (Ps 0).bits =>
        Fin.append ((Ps 0).send x) ((runTuple (Fin.tail Ps)).send x)
          (Fin.castAdd (runTuple (Fin.tail Ps)).bits i)) = (Ps 0).send x := by
      funext i
      exact Fin.append_left _ _ i
    have htail : (fun j : Fin (runTuple (Fin.tail Ps)).bits =>
        Fin.append ((Ps 0).send x) ((runTuple (Fin.tail Ps)).send x)
          (Fin.natAdd (Ps 0).bits j)) = (runTuple (Fin.tail Ps)).send x := by
      funext j
      exact Fin.append_right _ _ j
    have ih := run_runTuple (Fin.tail Ps) x y
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [runTuple, OneWayProtocol.run, Fin.cons_zero, hhead]
    | succ j =>
      simp only [runTuple, OneWayProtocol.run, Fin.cons_succ, htail]
      exact congrFun ih j

private theorem bits_runTuple_le :
    ∀ {k d : ℕ} {Ps : Fin k → OneWayProtocol X Y Z},
      (∀ i, (Ps i).bits ≤ d) → (runTuple Ps).bits ≤ k * d
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, d, Ps, h => by
    have h0 : (Ps 0).bits ≤ d := h 0
    have htail : (runTuple (Fin.tail Ps)).bits ≤ k * d := bits_runTuple_le fun j => h j.succ
    change (Ps 0).bits + (runTuple (Fin.tail Ps)).bits ≤ (k + 1) * d
    rw [Nat.add_mul, one_mul]
    omega

/-- Run `k` one-way protocols in parallel by concatenating Alice's messages, and combine Bob's
`k` local outputs via `g`. -/
def runAll {k : ℕ} (Ps : Fin k → OneWayProtocol X Y Bool)
    (g : (Fin k → Bool) → Bool) : OneWayProtocol X Y Bool where
  bits := (runTuple Ps).bits
  send := (runTuple Ps).send
  decide m y := g ((runTuple Ps).decide m y)

theorem run_runAll {k : ℕ} (Ps : Fin k → OneWayProtocol X Y Bool)
    (g : (Fin k → Bool) → Bool) (x : X) (y : Y) :
    (runAll Ps g).run x y = g fun i => (Ps i).run x y := by
  simp only [runAll, OneWayProtocol.run]
  exact congrArg g (run_runTuple Ps x y)

theorem bits_runAll_le {k d : ℕ} {Ps : Fin k → OneWayProtocol X Y Bool}
    {g : (Fin k → Bool) → Bool} (h : ∀ i, (Ps i).bits ≤ d) :
    (runAll Ps g).bits ≤ k * d :=
  bits_runTuple_le h

end OneWayProtocol

/-- A **public-coin one-way** classical communication protocol: a distribution over deterministic
one-way protocols (`PMF (OneWayProtocol X Y Z)`). -/
abbrev OneWayPublicCoin (X Y Z : Type*) : Type _ :=
  PMF (OneWayProtocol X Y Z)

namespace OneWayPublicCoin

variable {X Y Z : Type*}

/-- Worst-case bit cost over the support of a public-coin one-way protocol. -/
@[expose] noncomputable def cost (μ : OneWayPublicCoin X Y Z) : ℕ∞ :=
  PMF.maxCost OneWayProtocol.bits μ

/-- Error probability of a public-coin one-way protocol against relation `R` on `(x, y)`. -/
@[expose] noncomputable def errorProb (μ : OneWayPublicCoin X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) : ℝ :=
  (OneWayProtocol.randomizedCost X Y Z).errorProb μ (fun q z => R q.fst q.snd z) (x, y)

/-- `μ` solves `R` on promise set `S ⊆ X × Y` with worst-case error at most `ε`. -/
@[expose] def Solves (μ : OneWayPublicCoin X Y Z) (ε : ℝ) (R : X → Y → Z → Prop)
    (S : Set (X × Y)) : Prop :=
  (OneWayProtocol.randomizedCost X Y Z).Solves μ ε (fun q z => R q.fst q.snd z) S

/-- Public-coin one-way communication complexity `R^{→,pub}_ε(R)` on promise set `S ⊆ X × Y`: the
least worst-case message length of a public-coin one-way protocol solving `R` on `S` with error
at most `ε`, or `⊤` if none exists. -/
@[expose] noncomputable def ecomplexity (ε : ℝ) (R : X → Y → Z → Prop) (S : Set (X × Y)) : ℕ∞ :=
  (OneWayProtocol.randomizedCost X Y Z).ecomplexity ε (fun q z => R q.fst q.snd z) S

/-- Public-coin one-way communication complexity of computing a total function `f : X → Y → Z` with
worst-case error at most `ε`. -/
@[expose] noncomputable def ecomplexityFun (ε : ℝ) (f : X → Y → Z) : ℕ∞ :=
  ecomplexity ε (fun x y z => f x y = z) Set.univ

variable {μ : OneWayPublicCoin X Y Z} {ε : ℝ} {R : X → Y → Z → Prop} {S : Set (X × Y)}

theorem le_cost_of_mem_support {P : OneWayProtocol X Y Z} (hP : P ∈ μ.support) :
    (P.bits : ℕ∞) ≤ μ.cost :=
  PMF.le_maxCost hP

theorem ecomplexity_le_cost (h : μ.Solves ε R S) : ecomplexity ε R S ≤ μ.cost :=
  RandomizedCost.ecomplexity_le_maxCost h

theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity ε R S ↔ ∀ μ : OneWayPublicCoin X Y Z, μ.Solves ε R S → k ≤ μ.cost :=
  RandomizedCost.le_ecomplexity_iff

theorem ecomplexity_le_iff {k : ℕ} :
    ecomplexity ε R S ≤ k ↔ ∃ μ : OneWayPublicCoin X Y Z, μ.Solves ε R S ∧ μ.cost ≤ k :=
  RandomizedCost.ecomplexity_le_iff

theorem ecomplexityFun_le_iff {f : X → Y → Z} {k : ℕ} :
    ecomplexityFun ε f ≤ k ↔
      ∃ μ : OneWayPublicCoin X Y Z, μ.Solves ε (fun x y z => f x y = z) Set.univ ∧ μ.cost ≤ k :=
  ecomplexity_le_iff

/-- Precomposing inputs does not increase public-coin one-way communication complexity. -/
theorem ecomplexityFun_comap_le {X' Y' : Type*} (f : X → Y → Z) (a : X' → X) (b : Y' → Y) :
    ecomplexityFun ε (fun x' y' => f (a x') (b y')) ≤ ecomplexityFun ε f :=
  RandomizedCost.ecomplexity_comap_le
    (C := OneWayProtocol.randomizedCost X' Y' Z) (C' := OneWayProtocol.randomizedCost X Y Z)
    (S := fun q z => f q.1 q.2 = z) (A := Set.univ) (B := Set.univ) (ε := ε)
    (OneWayProtocol.comap a b) (fun q => (a q.1, b q.2))
    (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => trivial)

/-- Yao's averaging principle for public-coin one-way protocols, directly from `RandomizedCost`. -/
theorem Solves.exists_distributionalError_le {μ : OneWayPublicCoin X Y Z} {ε : ℝ}
    {R : X → Y → Z → Prop} {S : Set (X × Y)} (h : μ.Solves ε R S) (ν : PMF (X × Y))
    (hν : ∀ q ∈ ν.support, q ∈ S) :
    ∃ P ∈ μ.support, P.distributionalError ν R ≤ ε :=
  RandomizedCost.Solves.exists_distributionalError_le h ν hν

/-- **Yao's principle (easy direction)** for one-way protocols: under every distribution `ν`
supported on `S`, distributional one-way complexity is at most public-coin one-way complexity. -/
theorem distributionalComplexity_le_ecomplexity {ν : PMF (X × Y)}
    (hν : ∀ q ∈ ν.support, q ∈ S) :
    OneWayProtocol.distributionalComplexity ε R ν ≤ ecomplexity ε R S :=
  RandomizedCost.distributionalComplexity_le_ecomplexity hν

/-- **Yao's principle (hard direction)** for one-way protocols: on a finite promise set `S` with
nonempty output type `Z`, if every distribution on `S` admits a `c`-bit deterministic one-way
protocol with error at most `ε`, then `ecomplexity ε R S ≤ c`. -/
theorem ecomplexity_le_of_forall_distributionalComplexity_le [Finite S] [Nonempty Z] {c : ℕ}
    (h : ∀ ν : PMF (X × Y), (∀ q ∈ ν.support, q ∈ S) →
      OneWayProtocol.distributionalComplexity ε R ν ≤ c) :
    ecomplexity ε R S ≤ c :=
  RandomizedCost.ecomplexity_le_of_forall_distributionalComplexity_le
    ⟨⟨0, fun _ => Fin.elim0, fun _ _ => Classical.arbitrary Z⟩, Nat.zero_le c⟩ h

/-- **Yao's minimax principle** for one-way protocols on a finite promise set `S` [Yao1977]:
public-coin one-way communication complexity equals the supremum of distributional one-way
communication complexities over distributions supported on `S`. -/
theorem ecomplexity_eq_iSup_distributionalComplexity [Finite S] [Nonempty Z] :
    ecomplexity ε R S =
      ⨆ (ν : PMF (X × Y)) (_ : ∀ q ∈ ν.support, q ∈ S),
        OneWayProtocol.distributionalComplexity ε R ν :=
  RandomizedCost.ecomplexity_eq_iSup_distributionalComplexity
    ⟨⟨0, fun _ => Fin.elim0, fun _ _ => Classical.arbitrary Z⟩, rfl⟩

/-- **Majority error amplification** for public-coin one-way protocols computing a Boolean function:
reducing error `ε ≤ 1 / 2` to `(4 * ε * (1 - ε)) ^ r` multiplies one-way communication cost by at
most `2 * r`. -/
theorem ecomplexityFun_le_two_mul_mul {f : X → Y → Bool} (hε : ε ≤ 1 / 2) (r : ℕ) :
    ecomplexityFun ((4 * ε * (1 - ε)) ^ r) f ≤ 2 * r * ecomplexityFun ε f :=
  RandomizedCost.ecomplexityFun_le_two_mul_mul (C := OneWayProtocol.randomizedCost X Y Bool)
    (runAll := fun Ps g => OneWayProtocol.runAll Ps g)
    (fun Ps g q => OneWayProtocol.run_runAll Ps g q.1 q.2)
    (fun {_ _ _ g} h => OneWayProtocol.bits_runAll_le (g := g) h)
    ⟨⟨0, fun _ => Fin.elim0, fun _ _ => false⟩, rfl⟩ hε r

end OneWayPublicCoin

end Cslib.Communication
