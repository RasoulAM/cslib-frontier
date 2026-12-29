/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWin
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.LexSearch
import CslibFrontier.Tactic.PolyTime

/-!
# The algorithm of the win-win lemma

The algorithm of [Fortnow2026, Section 5.4] has two parts. The first part is a checking program,
whose accepting runs (`Acc`) are chains of configurations of the machine of `A` with proofs, in the
proof system `E`, that the circuits of small size do not satisfy the tableau claim of the previous
configuration. The second part, in this file, is the algorithm that searches for the last step of
an accepting run, and either reaches the end of the computation or shows that the proof system or
the circuit size must fail.

`Cslib.Complexity.TwoQueries.WinWinCore` lists what the second part needs from the first as a
structure: relations of the accepting runs and of the small circuits, a ranking of the runs by
the step they reach, the polynomial-time functions that read the answer, and the facts of
[Fortnow2026, Claim 11 and Section 5.4] about them. `WinWinCore.exists_alg` is the algorithm:
it asks `SAT` for the least accepting run in the order of `Cslib.BitString.binaryValue`, which
reaches the furthest step, and then for a circuit.

## Main definitions

* `Cslib.Complexity.TwoQueries.dataStr`: the input `(x, h, ℓ)` of the lemma as one string.
* `Cslib.Complexity.TwoQueries.WinWinCore`: the data and facts of the checking program.

## Main results

* `Cslib.Complexity.TwoQueries.WinWinCore.exists_alg`: the algorithm with the properties of
  Lemma 10, for a fixed `d`.
* `Cslib.Complexity.TwoQueries.winWin_of_core`: Lemma 10 from the data of the checking program.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.BitString (binaryValue)

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- The input `(x, h, ℓ)` of the algorithm of Lemma 10, as one string. -/
def dataStr (x : Str) (h ℓ : ℕ) : Str := encProd encBits (encProd encUnary encUnary) (x, h, ℓ)

/-- The string of a pair of strings, as it is encoded for the relations that are searched. -/
def pairStr (u y : Str) : Str := encProd encBits encBits (u, y)

/-- The data of the checking program that the algorithm of Lemma 10 needs, for a proof system `E`,
a problem `A` and a power `d`. The input of a run is `u = dataStr x h ℓ` with `x`, `h` and `ℓ` as in
Lemma 10, and `Acc` is the relation of `u` and the accepting runs `y`. The runs are ranked by
`rank`, the furthest step they reach, and `rank` is larger on the smaller runs. A circuit of
small size for the table `table (pairStr u y)` is a witness `c` of `circ`. -/
structure WinWinCore (E A : Set Str) (d : ℕ) where
  /-- The least `h` in terms of the length of the input. -/
  hmin : Polynomial ℕ
  /-- The accepting runs of an input. -/
  Acc : Set (Str × Str)
  /-- The length of the accepting runs. -/
  accLen : Polynomial ℕ
  /-- The accepting runs are checked in polynomial time. -/
  acc_P : Acc ∈ P (encProd encBits encBits)
  /-- The accepting runs of an input have the same length. -/
  acc_len : ∀ u y, (u, y) ∈ Acc → y.length = accLen.eval u.length
  /-- The furthest step that a run reaches. -/
  rank : Str × Str → ℕ
  /-- The run that is least as a binary number reaches the furthest step. -/
  rank_anti : ∀ u y y', (∀ m, binaryValue (y.take m) ≤ binaryValue (y'.take m)) →
    rank (u, y') ≤ rank (u, y)
  /-- Whether a run has reached the end of the computation. -/
  top : Str × Str → Bool
  /-- The answer that the last configuration of a run gives. -/
  fin : Str × Str → Bool
  /-- The circuits of small size for the table of a run. -/
  circ : Set (Str × Str)
  /-- The length of the circuits. -/
  cLen : Polynomial ℕ
  /-- The circuits are checked in polynomial time. -/
  circ_P : circ ∈ P (encProd encBits encBits)
  /-- The circuits of a run have the same length. -/
  circ_len : ∀ v c, (v, c) ∈ circ → c.length = cLen.eval v.length
  /-- The table of a run. -/
  table : Str → Str
  /-- The formula that a circuit of small size makes of a run. -/
  gap : Str × Str → Str
  top_pt : ComputableInPolyTime top (encProd encBits encBits) encBool
  fin_pt : ComputableInPolyTime fin (encProd encBits encBits) encBool
  table_pt : ComputableInPolyTime table encBits encBits
  gap_pt : ComputableInPolyTime gap (encProd encBits encBits) encBits
  /-- The first configuration is an accepting run. -/
  exists_acc : ∀ x h ℓ, hmin.eval x.length ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
    ∃ y, (dataStr x h ℓ, y) ∈ Acc
  /-- A run that has reached the end of the computation gives the answer of `A`. -/
  fin_iff : ∀ x h ℓ y, hmin.eval x.length ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
    (dataStr x h ℓ, y) ∈ Acc → top (dataStr x h ℓ, y) = true →
      (fin (dataStr x h ℓ, y) = true ↔ x ∈ A)
  /-- If no circuit of small size has the table of a run, the table is hard. -/
  hard : ∀ x h ℓ y, hmin.eval x.length ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
    (dataStr x h ℓ, y) ∈ Acc → top (dataStr x h ℓ, y) = false →
    (¬ ∃ c, (pairStr (dataStr x h ℓ) y, c) ∈ circ) →
      (table (pairStr (dataStr x h ℓ) y)).length = 2 ^ ℓ ∧
        ∀ t : ℕ, t ^ 4 ≤ h → HardTable ℓ t (table (pairStr (dataStr x h ℓ) y))
  /-- The formula of a circuit of small size is long and not satisfiable. -/
  gap_spec : ∀ x h ℓ y c, hmin.eval x.length ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
    (dataStr x h ℓ, y) ∈ Acc → top (dataStr x h ℓ, y) = false →
    (pairStr (dataStr x h ℓ) y, c) ∈ circ →
      h ≤ (gap (pairStr (dataStr x h ℓ) y, c)).length ∧ gap (pairStr (dataStr x h ℓ) y, c) ∉ 𝒮
  /-- If the formula of a circuit of small size has a proof in `E`, the run goes further. -/
  gap_max : ∀ x h ℓ y c, hmin.eval x.length ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
    (dataStr x h ℓ, y) ∈ Acc → top (dataStr x h ℓ, y) = false →
    (pairStr (dataStr x h ℓ) y, c) ∈ circ → gap (pairStr (dataStr x h ℓ) y, c) ∈ E →
      ∃ y', (dataStr x h ℓ, y') ∈ Acc ∧ rank (dataStr x h ℓ, y) < rank (dataStr x h ℓ, y')

namespace WinWinCore

variable {E A : Set Str} {d : ℕ}

/-- **The algorithm of Lemma 10** [Fortnow2026, Section 5.4]. -/
theorem exists_alg (K : WinWinCore E A d) :
    ∃ alg : Str × ℕ × ℕ → Bool × Bool × Str,
      ComputableInPolyTimeWithOracle 𝒮 alg (encProd encBits (encProd encUnary encUnary))
        (encProd encBool (encProd encBool encBits)) ∧
      ∀ (x : Str) (h ℓ : ℕ), K.hmin.eval x.length ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
        ∀ (o₁ o₂ : Bool) (u : Str), alg (x, h, ℓ) = (o₁, o₂, u) →
          (o₁ = false → (o₂ = true ↔ x ∈ A)) ∧
          (o₁ = true → o₂ = false → h ≤ u.length ∧ u ∉ 𝒮 ∧ u ∉ E) ∧
          (o₁ = true → o₂ = true → u.length = 2 ^ ℓ ∧ ∀ t : ℕ, t ^ 4 ≤ h → HardTable ℓ t u) := by
  obtain ⟨-, findA, -, hfindA, -, hfindAspec⟩ :=
    exists_lexmin_search K.acc_P K.acc_len
  obtain ⟨hasC, findC, hhasC, hfindC, hhasCiff, hfindCspec⟩ :=
    exists_lexmin_search K.circ_P K.circ_len
  let stage (p : Str × Str) (r : Bool × Str) : Bool × Bool × Str :=
    if K.top p = true then (false, K.fin p, [])
    else if r.1 = true then (true, false, K.gap (pairStr p.1 p.2, r.2))
    else (true, true, K.table (pairStr p.1 p.2))
  have hpair : ComputableInPolyTime (fun p : Str × Str => pairStr p.1 p.2)
      (encProd encBits encBits) encBits := .of_eq fun _ => rfl
  have hdata : ComputableInPolyTime (fun a : Str × ℕ × ℕ => dataStr a.1 a.2.1 a.2.2)
      (encProd encBits (encProd encUnary encUnary)) encBits := .of_eq fun _ => rfl
  have hstage : ComputableInPolyTimeWithOracle 𝒮 (fun p : Str × Str =>
      stage p (hasC (pairStr p.1 p.2), findC (pairStr p.1 p.2)))
      (encProd encBits encBits) (encProd encBool (encProd encBool encBits)) := by
    refine ((hhasC.prod hfindC).preprocess hpair).map_with
      (g := fun p r => stage p (r.1, r.2)) ?_
    have := K.top_pt
    have := K.fin_pt
    have := K.table_pt
    have := K.gap_pt
    have := hpair
    polytime
  have hcore : ComputableInPolyTimeWithOracle 𝒮 (fun u : Str =>
      stage (u, findA u) (hasC (pairStr u (findA u)), findC (pairStr u (findA u)))) encBits
      (encProd encBool (encProd encBool encBits)) :=
    hstage.comp_with hfindA
  refine ⟨fun a => stage (dataStr a.1 a.2.1 a.2.2, findA (dataStr a.1 a.2.1 a.2.2))
      (hasC (pairStr (dataStr a.1 a.2.1 a.2.2) (findA (dataStr a.1 a.2.1 a.2.2))),
        findC (pairStr (dataStr a.1 a.2.1 a.2.2) (findA (dataStr a.1 a.2.1 a.2.2)))),
    hcore.preprocess hdata, fun x h ℓ h1 h2 h3 => ?_⟩
  dsimp only
  intro o₁ o₂ u hO
  obtain ⟨y0, hy0⟩ := K.exists_acc x h ℓ h1 h2 h3
  have hleast := hfindAspec (dataStr x h ℓ) ⟨y0, hy0⟩
  generalize findA (dataStr x h ℓ) = y at hleast hO
  have hyA : (dataStr x h ℓ, y) ∈ K.Acc := hleast.1
  have hrank : ∀ y', (dataStr x h ℓ, y') ∈ K.Acc →
      K.rank (dataStr x h ℓ, y') ≤ K.rank (dataStr x h ℓ, y) :=
    fun y' hy' => K.rank_anti _ y y'
      (hleast.binaryValue_take_le hy' ((K.acc_len _ _ hyA).trans (K.acc_len _ _ hy').symm))
  by_cases ht : K.top (dataStr x h ℓ, y) = true
  · simp only [stage, ht, ite_true, Prod.mk.injEq] at hO
    obtain ⟨rfl, rfl, rfl⟩ := hO
    exact ⟨fun _ => K.fin_iff x h ℓ y h1 h2 h3 hyA ht, by simp, by simp⟩
  · have ht' : K.top (dataStr x h ℓ, y) = false := by simpa using ht
    by_cases hc : hasC (pairStr (dataStr x h ℓ) y) = true
    · obtain ⟨c, hcm⟩ := (hhasCiff _).mp hc
      obtain ⟨hmem, -⟩ := hfindCspec _ ⟨c, hcm⟩
      obtain ⟨hlen, hns⟩ := K.gap_spec x h ℓ y _ h1 h2 h3 hyA ht' hmem
      simp only [stage, ht, hc, ite_true] at hO
      obtain ⟨rfl, rfl, rfl⟩ := hO
      refine ⟨by simp, fun _ _ => ⟨hlen, hns, fun hE => ?_⟩, by simp⟩
      obtain ⟨y', hy'A, hlt⟩ := K.gap_max x h ℓ y _ h1 h2 h3 hyA ht' hmem hE
      exact absurd (hrank y' hy'A) (not_le.mpr hlt)
    · have hno : ¬ ∃ c, (pairStr (dataStr x h ℓ) y, c) ∈ K.circ :=
        fun ⟨c, hcm⟩ => hc ((hhasCiff _).mpr ⟨c, hcm⟩)
      simp only [stage, ht, hc] at hO
      obtain ⟨rfl, rfl, rfl⟩ := hO
      exact ⟨by simp, by simp, fun _ _ => K.hard x h ℓ y h1 h2 h3 hyA ht' hno⟩

end WinWinCore

/-- **Lemma 10 from the data of the checking program** [Fortnow2026, Section 5]: if for every
sound proof system `E` in `NP` and every `A` in `PSPACE` the checking program has the data of
`WinWinCore` for every large enough `d`, the win-win lemma holds. -/
theorem winWin_of_core
    (H : ∀ E : Set Str, E ∈ NP encBits → (∀ u ∈ E, u ∉ 𝒮) → ∀ A : Set Str, A ∈ PSPACE encBits →
      ∃ d₀ : ℕ, ∀ d, d₀ ≤ d → Nonempty (WinWinCore E A d)) : WinWin := by
  intro E hE hsound A hA
  obtain ⟨d₀, hd⟩ := H E hE hsound A hA
  refine ⟨d₀, fun d hd0 => ?_⟩
  obtain ⟨K⟩ := hd d hd0
  obtain ⟨alg, halg, hspec⟩ := K.exists_alg
  exact ⟨K.hmin, alg, halg, fun x h ℓ h1 h2 h3 => hspec x h ℓ h1 h2 h3⟩

end Cslib.Complexity.TwoQueries
