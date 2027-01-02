/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Dichotomy
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.FirstGap
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Pad
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProofSystem
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.WordCode
import CslibFrontier.Tactic.PolyTime

/-!
# A search algorithm and a proof system from the two-queries hypothesis

[Fortnow2026, Theorem 15, (a) ⇒ (b)]. Let `E` and `V` be as in gap decoding (Lemma 6), which
applies because `PH ⊆ P^{NP[1]}` gives `P^{NP[1]} = P^{NP[2]}`, and let a *gap* be an
unsatisfiable string outside `E`. The least gap of each length window `[n, N n]`
is described by bits that form a problem in `PH` (`Cslib.Complexity.TwoQueries.firstLang`),
hence in `P^{NP[1]}` if `PH = P^{NP[1]}` (Theorem 1 of the paper): each bit is `p ⊕ s ∘ q` for
polynomial-time `p` and `q`, where the requests `q (n, i)` are padded to length at least
`Cslib.Complexity.SAT.queryBound n`, which bounds the size of every formula that the
self-reduction of a formula of size at most `n` asks about.

The search algorithm at scale `n` runs that self-reduction on `z`, with `V` under each request
`q (n, i)` as its decision procedure, and returns the first result that satisfies `z`, as the
paper's `D` does: if one of the requests is a gap, `V` is right on every formula that the
self-reduction asks about, so the algorithm finds an assignment of every satisfiable `z` of size
at most `n`. A proof at scale `n` is a certificate for all the answers `s (q (n, i))`, which are
certifiable (a satisfying assignment, or a proof in `E`) when no request is a gap. They give the
bits of the least gap `u`, and `z` is proved unsatisfiable by `V (u, z) = false`, or, when the
bits say there is no gap, by a proof in `E` of a padding of `z` of length at most `N n`.

## Main results

* `Cslib.Complexity.TwoQueries.Dichotomy.Finds`: the search of a pair returns satisfying
  assignments, which are found in polynomial time.
* `Cslib.Complexity.TwoQueries.exists_finds_of_PH_subset`: a pair `(D, P)` as in
  `Cslib.Complexity.TwoQueries.Dichotomy` whose search returns assignments, from
  `PH ⊆ P^{NP[1]}`.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity
open Cslib.BitString (decodeWord encodeWord decodeWord_encodeWord length_encodeWord)

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- **The search of a pair returns satisfying assignments**, as the algorithm `D` of
[Fortnow2026, Section 7] does: a polynomial-time `find` gives, for each scale `n` and string `z`,
a candidate certificate for `SAT.verifier`, and `search (n, z)` holds exactly when it satisfies a
formula that `z` encodes. The paper's `D(1ⁿ, z)` returns `find (n, z)` in that case and `⊥`
otherwise. -/
def Dichotomy.Finds (d : Dichotomy) : Prop :=
  ∃ find : ℕ × Str → Str, ComputableInPolyTime find (encProd encUnary encBits) encBits ∧
    ∀ n z, d.search (n, z) = true ↔ ∃ φ, encCNF φ = z ∧ SAT.verifier (φ, find (n, z)) = true

end Cslib.Complexity.TwoQueries

end

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity
open Cslib.BitString (decodeWord encodeWord decodeWord_encodeWord length_encodeWord)

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- **A scaled proof system from a problem in `NP`.** The proofs at scale `n` of `z` are the
certificates of `(n, z)`, when `|z| ≤ n`; their length is bounded by a polynomial in `n`. -/
private theorem exists_scaled_proof_system {Ψ : Set (ℕ × Str)}
    (h : Ψ ∈ NP (encProd encUnary encBits)) :
    ∃ (verify : ℕ × Str × Str → Bool) (B : Polynomial ℕ),
      ComputableInPolyTime verify (encProd encUnary (encProd encBits encBits)) encBool ∧
      (∀ n z w, verify (n, z, w) = true → w.length ≤ B.eval n) ∧
      (∀ n z w, verify (n, z, w) = true → (n, z) ∈ Ψ) ∧
      ∀ n z, z.length ≤ n → (n, z) ∈ Ψ → ∃ w, verify (n, z, w) = true := by
  obtain ⟨p, V, hV, hΨ⟩ := mem_NP.mp h
  refine ⟨fun x => decide (x.2.1.length ≤ x.1) && V ((x.1, x.2.1), x.2.2) &&
    decide (x.2.2.length = p.eval (2 * x.1 + 1 + x.2.1.length)), p.comp (3 * Polynomial.X + 1),
    ?_, ?_, ?_, ?_⟩
  · have := hV
    have := unary_eval p
    polytime
  · rintro n z w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hz, -⟩, hl⟩ := hw
    rw [hl, Polynomial.eval_comp]
    exact p.eval_mono (by simp; omega)
  · rintro n z w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨-, hv⟩, hl⟩ := hw
    refine (hΨ (n, z)).mpr ⟨w, ?_, hv⟩
    rw [hl]
    simp [encProd_apply, encUnary_apply, encBits_apply]
  · intro n z hz hmem
    obtain ⟨w, hl, hv⟩ := (hΨ (n, z)).mp hmem
    refine ⟨w, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hz, hv⟩, ?_⟩
    rw [hl]
    simp [encProd_apply, encUnary_apply, encBits_apply]

/-- **The certifiable answers**: `(q, true)` with `q` satisfiable, and `(q, false)` with a proof
of `q` in `E`. -/
private def certSet (E : Set Str) : Set (Str × Bool) :=
  {x | (x.2 = true ∧ x.1 ∈ 𝒮) ∨ (x.2 = false ∧ x.1 ∈ E)}

/-- The certifiable answers form a problem in `NP`. -/
private theorem certSet_mem_NP {E : Set Str} (hE : E ∈ NP encBits) :
    certSet E ∈ NP (encProd encBits encBool) := by
  have h1 : {x : Str × Bool | x.2 = true ∧ x.1 ∈ 𝒮} ∈ NP (encProd encBits encBool) :=
    mem_NP_of_guard (c := fun x => x.2) (by polytime)
      (PolyTimeReducible.mem_NP (A := {x : Str × Bool | x.1 ∈ 𝒮})
        ⟨fun x => x.1, by polytime, fun _ => Iff.rfl⟩ image_SAT_mem_NP)
      fun x => by simp
  have h2 : {x : Str × Bool | x.2 = false ∧ x.1 ∈ E} ∈ NP (encProd encBits encBool) :=
    mem_NP_of_guard (c := fun x => !x.2) (by polytime)
      (PolyTimeReducible.mem_NP (A := {x : Str × Bool | x.1 ∈ E})
        ⟨fun x => x.1, by polytime, fun _ => Iff.rfl⟩ hE)
      fun x => by simp
  exact union_mem_NP h1 h2

open Classical in
/-- **The data of the proof of [Fortnow2026, Theorem 15, (a) ⇒ (b)]**: gap decoding data `E`
and `V`, a padding `pd` of strings to length at least `n` and at most `Nn n`, and the bits of the
least gap (`firstLang`) written as `p ⊕ s ∘ q` with requests `q (n, i)` of length at least
`SAT.queryBound n`. -/
structure DichotomySetup where
  /-- The instances with a proof in `R`. -/
  E : Set Str
  /-- The gap decoder. -/
  V : Str × Str → Bool
  /-- The upper bound of the window of the lengths of gaps. -/
  Nn : Polynomial ℕ
  /-- The padding of a string at scale `n`. -/
  pd : ℕ × Str → Str
  /-- The `⊕` part of the bits. -/
  p : ℕ × ℕ → Bool
  /-- The requests of the bits. -/
  q : ℕ × ℕ → Str
  hE : E ∈ NP encBits
  hEs : ∀ u ∈ E, u ∉ 𝒮
  hV : ComputableInPolyTime V (encProd encBits encBits) encBool
  hVc : ∀ u z, u ∉ 𝒮 → u ∉ E → z.length ≤ u.length → (V (u, z) = true ↔ z ∈ 𝒮)
  hpd : ComputableInPolyTime pd (encProd encUnary encBits) encBits
  hpd_iff : ∀ a, pd a ∈ 𝒮 ↔ a.2 ∈ 𝒮
  hpd_ge : ∀ a, a.1 ≤ (pd a).length
  hpd_le : ∀ n z, z.length ≤ n → (pd (n, z)).length ≤ Nn.eval n
  hp : ComputableInPolyTime p (encProd encUnary encUnary) encBool
  hq : ComputableInPolyTime q (encProd encUnary encUnary) encBits
  hq_ge : ∀ a, SAT.queryBound a.1 ≤ (q a).length
  hpq : ∀ a, a ∈ firstLang ((𝒮 ∪ E)ᶜ) Nn.eval ↔ xor (p a) (decide (q a ∈ 𝒮)) = true

/-- A Boolean identity: `M ↔ p ⊕ s` gives `[M] ⊕ p = s`. -/
private theorem xor_decide_eq (M : Prop) [Decidable M] (pp s : Bool) (h : M ↔ xor pp s = true) :
    xor (decide M) pp = s := by
  by_cases hM : M <;> cases pp <;> cases s <;> simp_all

namespace DichotomySetup

variable (Z : DichotomySetup)

/-- **The attempt under request `i`**: the self-reduction of the formula that `z` encodes, with
the decoder `V` under the request `q (n, i)` as its decision procedure. -/
private def attempt (x : ℕ × Str) (i : ℕ) : Str :=
  SAT.search (fun ψ => Z.V (Z.q (x.1, i), encCNF ψ)) (cnfDecoder.decode x.2)

private theorem attempt_pt : ComputableInPolyTime (fun y : (ℕ × Str) × ℕ => Z.attempt y.1 y.2)
    (encProd (encProd encUnary encBits) encUnary) encBits := by
  have := Z.hV
  have := Z.hq
  have := cnfDecoder.computableInPolyTime
  have : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits := .of_eq fun _ => rfl
  unfold attempt
  exact SAT.computableInPolyTime_search (by polytime) (by polytime)

/-- **The search algorithm** of [Fortnow2026, Theorem 15]: the first attempt that satisfies the
formula that `z` encodes, as a certificate for `SAT.verifier`, or `[]` if there is none. -/
private def find (x : ℕ × Str) : Str :=
  (((List.range (Z.Nn.eval x.1 + 2)).map fun i => Z.attempt x i).filter
    fun c => SAT.verifier (cnfDecoder.decode x.2, c)).getD 0 []

private theorem find_pt : ComputableInPolyTime Z.find (encProd encUnary encBits) encBits := by
  have := Z.attempt_pt
  have := cnfDecoder.computableInPolyTime
  have := SAT.computableInPolyTime_verifier
  have := unary_eval Z.Nn
  unfold find
  polytime

/-- **The search succeeds** when `z` encodes a formula that `find (n, z)` satisfies. -/
private def search (x : ℕ × Str) : Bool :=
  decide (encCNF (cnfDecoder.decode x.2) = x.2) && SAT.verifier (cnfDecoder.decode x.2, Z.find x)

private theorem search_pt : ComputableInPolyTime Z.search (encProd encUnary encBits) encBool := by
  have := Z.find_pt
  have := cnfDecoder.computableInPolyTime
  have := SAT.computableInPolyTime_verifier
  have : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits := .of_eq fun _ => rfl
  unfold search
  polytime

/-- **The search returns satisfying assignments**: it succeeds on `z` exactly when `find (n, z)`
satisfies a formula that `z` encodes. -/
private theorem search_iff (n : ℕ) (z : Str) :
    Z.search (n, z) = true ↔ ∃ φ, encCNF φ = z ∧ SAT.verifier (φ, Z.find (n, z)) = true := by
  simp only [search, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨φ, rfl, h⟩
  rw [cnfDecoder.decode_enc]
  exact ⟨rfl, h⟩

/-- **The search is sound.** -/
private theorem search_sound (n : ℕ) (z : Str) (h : Z.search (n, z) = true) : z ∈ 𝒮 := by
  obtain ⟨φ, rfl, h⟩ := (Z.search_iff n z).mp h
  exact ⟨φ, ⟨_, h⟩, rfl⟩

/-- **The problem that the proofs certify**: at scale `n`, the string `z` has size at most `n`
and there is a list `b` of `Nn n + 2` bits, whose entries are `p ⊕ s ∘ q` with each answer
`s (q (n, i))` certifiable, such that either the first bit says there is a gap and the
string `u` of the remaining bits is a gap on which `V` rejects `z`, or it says there is none and a
padding of `z` has a proof in `E`. -/
private def Phi (a : ℕ × Str) (b : Str) : Prop :=
  b.length = Z.Nn.eval a.1 + 2 ∧
  (∀ i < Z.Nn.eval a.1 + 2,
    (Z.q (a.1, i), xor (b.getD i false) (Z.p (a.1, i))) ∈ certSet Z.E) ∧
  ((b.getD 0 false = true ∧ Z.V (decodeWord (b.drop 1), a.2) = false) ∨
    (b.getD 0 false = false ∧ Z.pd a ∈ Z.E))

/-- **The proved instances**. -/
private def Psi : Set (ℕ × Str) := {a | a.2.length ≤ a.1 ∧ ∃ b, Z.Phi a b}

/-- **The proved instances form a problem in `NP`.** -/
private theorem psi_mem_NP : Z.Psi ∈ NP (encProd encUnary encBits) := by
  have hT1 : {x : (ℕ × Str) × Str | ∀ i < Z.Nn.eval x.1.1 + 2,
      (Z.q (x.1.1, i), xor (x.2.getD i false) (Z.p (x.1.1, i))) ∈ certSet Z.E} ∈
      NP (encProd (encProd encUnary encBits) encBits) := by
    have := unary_eval Z.Nn
    refine PolyTimeCTTReducible.mem_NP (B := {y : ((ℕ × Str) × Str) × ℕ |
      (Z.q (y.1.1.1, y.2), xor (y.1.2.getD y.2 false) (Z.p (y.1.1.1, y.2))) ∈ certSet Z.E})
      ⟨fun x => Z.Nn.eval x.1.1 + 2, id, ⟨by polytime, by polytime⟩, fun _ => Iff.rfl⟩ ?_
    · have := Z.hp
      have := Z.hq
      exact PolyTimeReducible.mem_NP ⟨fun y => (Z.q (y.1.1.1, y.2),
          xor (y.1.2.getD y.2 false) (Z.p (y.1.1.1, y.2))), by polytime, fun _ => Iff.rfl⟩
        (certSet_mem_NP Z.hE)
  have hT2 : {x : (ℕ × Str) × Str | x.2.length = Z.Nn.eval x.1.1 + 2} ∈
      NP (encProd (encProd encUnary encBits) encBits) := by
    refine P_subset_NP ⟨fun x => decide (x.2.length = Z.Nn.eval x.1.1 + 2), ?_,
      fun x => by simp⟩
    have := unary_eval Z.Nn
    polytime
  have hT3a : {x : (ℕ × Str) × Str | x.2.getD 0 false = true ∧
      Z.V (decodeWord (x.2.drop 1), x.1.2) = false} ∈
      NP (encProd (encProd encUnary encBits) encBits) := by
    refine P_subset_NP ⟨fun x => x.2.getD 0 false &&
      !Z.V (decodeWord (x.2.drop 1), x.1.2), ?_, fun x => by simp⟩
    have := Z.hV
    have := bitsDecodeWord
    polytime
  have hT3b : {x : (ℕ × Str) × Str | x.2.getD 0 false = false ∧ Z.pd x.1 ∈ Z.E} ∈
      NP (encProd (encProd encUnary encBits) encBits) :=
    mem_NP_of_guard (c := fun x => !x.2.getD 0 false) (by polytime)
      (PolyTimeReducible.mem_NP (A := {x : (ℕ × Str) × Str | Z.pd x.1 ∈ Z.E})
        ⟨fun x => Z.pd x.1, by have := Z.hpd; polytime, fun _ => Iff.rfl⟩ Z.hE)
      fun x => by simp
  have hB : {x : (ℕ × Str) × Str | Z.Phi x.1 x.2} ∈
      NP (encProd (encProd encUnary encBits) encBits) := by
    convert inter_mem_NP hT2 (inter_mem_NP hT1 (union_mem_NP hT3a hT3b)) using 1
    ext x
    simp only [Phi, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
  have hex := mem_NP_setOf_exists_mem (enc := encProd encUnary encBits) (D := Decoder.bits)
    hB (Z.Nn + 2)
  refine mem_NP_of_guard (c := fun a => decide (a.2.length ≤ a.1)) (by polytime) hex fun a => ?_
  simp only [Psi, Set.mem_ofPred_eq, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun ⟨b, hb⟩ => ⟨b, ?_, hb⟩, fun ⟨b, _, hb⟩ => ⟨b, hb⟩⟩
  simp only [encBits_apply, Polynomial.eval_add, Polynomial.eval_ofNat, hb.1]
  have h1 := Z.Nn.eval_mono (show a.1 ≤ (encProd encUnary encBits a).length by
    simp only [length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
    omega)
  omega

/-- Bit `i` of a certified list is the membership of `(n, i)` in the language of the least gap:
the certified answer is `s (q (n, i))`. -/
private theorem getD_iff_mem {n i : ℕ} {b : Str}
    (h : (Z.q (n, i), xor (b.getD i false) (Z.p (n, i))) ∈ certSet Z.E) :
    b.getD i false = true ↔ (n, i) ∈ firstLang ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval := by
  classical
  rw [Z.hpq]
  have hc : decide (Z.q (n, i) ∈ 𝒮) = xor (b.getD i false) (Z.p (n, i)) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      rw [h1]
      exact decide_eq_true h2
    · dsimp only at h1 h2
      rw [h1]
      exact decide_eq_false (Z.hEs _ h2)
  rw [hc]
  cases b.getD i false <;> cases Z.p (n, i) <;> simp

/-- **A flag that says there is a gap** gives a least word at scale `n`. -/
private theorem exists_least {n : ℕ} (h : (n, 0) ∈ firstLang ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval) :
    ∃ w₀, Cslib.BitString.IsLeastBinary (Cand ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval n) w₀ := by
  simp only [firstLang, Set.mem_ofPred_eq] at h
  obtain ⟨w, hw, -⟩ := h
  exact ⟨w, hw⟩

/-- **The remaining bits of a correct list are the least word**, whose string is a gap of length
at least `n` when the flag says there is one. -/
private theorem gap_of_flag {n : ℕ} {b : Str} (hb : b.length = Z.Nn.eval n + 2)
    (hbits : ∀ i < Z.Nn.eval n + 2,
      (b.getD i false = true ↔ (n, i) ∈ firstLang ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval))
    (h0 : b.getD 0 false = true) :
    decodeWord (b.drop 1) ∉ 𝒮 ∧ decodeWord (b.drop 1) ∉ Z.E ∧
      n ≤ (decodeWord (b.drop 1)).length := by
  obtain ⟨w₀, hw₀⟩ := Z.exists_least ((hbits 0 (by omega)).1 h0)
  have hdrop : b.drop 1 = w₀ := by
    refine List.ext_getElem (by simp only [List.length_drop, hb, hw₀.1.1]; omega)
      fun j h1 h2 => ?_
    have hj : j < Z.Nn.eval n + 1 := hw₀.1.1 ▸ h2
    have h3 := hbits (j + 1) (by omega)
    rw [mem_firstLang_iff hw₀] at h3
    have h4 : b.getD (j + 1) false = (b.drop 1)[j] := by
      rw [List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
      simp [Nat.add_comm]
    have h5 : w₀.getD j false = w₀[j] := List.getD_eq_getElem _ _ h2
    refine Bool.eq_iff_iff.mpr ?_
    rw [← h4, ← h5, h3]
    simp
  rw [hdrop]
  have hu := hw₀.1.2.2
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hu
  exact ⟨hu.1, hu.2, hw₀.1.2.1⟩

/-- **Soundness of the proofs**: an instance with a certificate is unsatisfiable. -/
private theorem psi_sound {n : ℕ} {z : Str} (h : (n, z) ∈ Z.Psi) : z ∉ 𝒮 := by
  obtain ⟨hz, b, hb, hcert, hcase⟩ := h
  have hbits : ∀ i < Z.Nn.eval n + 2,
      (b.getD i false = true ↔ (n, i) ∈ firstLang ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval) :=
    fun i hi => Z.getD_iff_mem (hcert i hi)
  rcases hcase with ⟨h0, hV⟩ | ⟨-, hE⟩
  · obtain ⟨hu1, hu2, hu3⟩ := Z.gap_of_flag hb hbits h0
    intro hzS
    have hV' : Z.V (decodeWord (b.drop 1), z) = false := hV
    have := (Z.hVc _ z hu1 hu2 (hz.trans hu3)).mpr hzS
    rw [hV'] at this
    exact Bool.false_ne_true this
  · exact fun hzS => Z.hEs _ hE ((Z.hpd_iff _).mpr hzS)

/-- **Completeness of the proofs**: when every request `q (n, i)` is satisfiable or in `E`, each
unsatisfiable `z` of size at most `n` has a certificate. -/
private theorem psi_complete {n : ℕ} {z : Str} (hz : z.length ≤ n) (hnz : z ∉ 𝒮)
    (hall : ∀ i < Z.Nn.eval n + 2, Z.q (n, i) ∈ 𝒮 ∨ Z.q (n, i) ∈ Z.E) :
    (n, z) ∈ Z.Psi := by
  classical
  set b : Str := (List.range (Z.Nn.eval n + 2)).map fun i =>
    decide ((n, i) ∈ firstLang ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval) with hbdef
  have hbl : b.length = Z.Nn.eval n + 2 := by simp [hbdef]
  have hbget : ∀ i < Z.Nn.eval n + 2,
      b.getD i false = decide ((n, i) ∈ firstLang ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [hbdef]
  have hbits : ∀ i < Z.Nn.eval n + 2,
      (b.getD i false = true ↔ (n, i) ∈ firstLang ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval) := by
    intro i hi
    rw [hbget i hi]
    exact decide_eq_true_iff
  refine ⟨hz, b, hbl, fun i hi => ?_, ?_⟩
  · have hx : xor (b.getD i false) (Z.p (n, i)) = decide (Z.q (n, i) ∈ 𝒮) := by
      rw [hbget i hi]
      exact xor_decide_eq _ _ _ (Z.hpq (n, i))
    rw [hx]
    rcases hall i hi with h | h
    · exact Or.inl ⟨decide_eq_true h, h⟩
    · exact Or.inr ⟨decide_eq_false (Z.hEs _ h), h⟩
  · by_cases hL0 : (n, 0) ∈ firstLang ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval
    · left
      have hb0 : b.getD 0 false = true := (hbits 0 (by omega)).2 hL0
      refine ⟨hb0, ?_⟩
      obtain ⟨hu1, hu2, hu3⟩ := Z.gap_of_flag hbl hbits hb0
      by_contra hV
      exact hnz ((Z.hVc _ z hu1 hu2 (hz.trans hu3)).mp (by simpa using hV))
    · right
      refine ⟨?_, ?_⟩
      · rw [hbget 0 (by omega)]
        exact decide_eq_false hL0
      · by_contra hE
        have hpdS : Z.pd (n, z) ∉ 𝒮 := fun h => hnz ((Z.hpd_iff _).mp h)
        obtain ⟨w, hwl, hw⟩ : ∃ w, w.length = Z.Nn.eval n + 1 ∧ decodeWord w = Z.pd (n, z) :=
          ⟨_, length_encodeWord (Z.hpd_le n z hz), decodeWord_encodeWord _ _⟩
        have hcand : Cand ((𝒮 ∪ Z.E)ᶜ) Z.Nn.eval n w :=
          ⟨hwl, by rw [hw]; exact Z.hpd_ge (n, z), by rw [hw]; simp [hpdS, hE]⟩
        obtain ⟨w₀, hw₀⟩ := Cslib.BitString.exists_isLeastBinary ⟨w, hcand⟩
        exact hL0 ((mem_firstLang_iff hw₀ 0).mpr (Or.inl rfl))

/-- **Where the search misses, every request is certifiable**: if a satisfiable `z₀` of size at
most `n` gets no assignment, no request `q (n, i)` is a gap, since under a gap the decoder `V` is
right on every formula that the self-reduction of `z₀` asks about
(`Cslib.Complexity.SAT.verifier_search`). -/
private theorem request_certifiable {n : ℕ} {z₀ : Str} (hz₀ : z₀ ∈ 𝒮) (hl : z₀.length ≤ n)
    (hs : Z.search (n, z₀) = false) :
    ∀ i < Z.Nn.eval n + 2, Z.q (n, i) ∈ 𝒮 ∨ Z.q (n, i) ∈ Z.E := by
  intro i hi
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.mp hcon
  obtain ⟨φ, hφ, rfl⟩ := hz₀
  have hv : SAT.verifier (φ, Z.attempt (n, encCNF φ) i) = true := by
    simp only [attempt, cnfDecoder.decode_enc]
    refine SAT.verifier_search (fun ψ hψ => ?_) hφ
    rw [Z.hVc _ _ h1 h2 (hψ.trans ((SAT.queryBound_mono hl).trans (Z.hq_ge (n, i))))]
    exact ⟨fun ⟨ψ', h, he⟩ => encCNF.injective he ▸ h, fun h => ⟨_, h, rfl⟩⟩
  have hmem : Z.attempt (n, encCNF φ) i ∈
      ((List.range (Z.Nn.eval n + 2)).map fun j => Z.attempt (n, encCNF φ) j).filter
        fun c => SAT.verifier (cnfDecoder.decode (encCNF φ), c) := by
    rw [cnfDecoder.decode_enc]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hv⟩
  obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have hc := (List.mem_filter.mp (hcl ▸ List.mem_cons_self : c ∈ _)).2
  rw [cnfDecoder.decode_enc] at hc
  have : Z.search (n, encCNF φ) = true := by
    refine (Z.search_iff n _).mpr ⟨φ, rfl, ?_⟩
    simp only [find, hcl, List.getD_cons_zero]
    exact hc
  rw [hs] at this
  exact Bool.false_ne_true this

include Z in
/-- **A search algorithm that returns assignments and a scaled proof system that cannot both
fail** [Fortnow2026, Theorem 15 (b)]. -/
private theorem exists_finds : ∃ d : Dichotomy, d.Finds := by
  obtain ⟨verify, B, hverify, hlen, hsound, hcomp⟩ := exists_scaled_proof_system Z.psi_mem_NP
  refine ⟨⟨Z.search, verify, B, Z.search_pt, hverify, Z.search_sound,
    fun n z w h => Z.psi_sound (hsound n z w h), hlen, fun n => ?_⟩, Z.find, Z.find_pt,
    Z.search_iff⟩
  by_cases hD : ∀ z ∈ 𝒮, z.length ≤ n → Z.search (n, z) = true
  · exact Or.inl hD
  · right
    push Not at hD
    obtain ⟨z₀, hz₀, hl, hs⟩ := hD
    intro z hz hzn
    exact hcomp n z hzn
      (Z.psi_complete hzn hz (Z.request_certifiable hz₀ hl (by simpa using hs)))

end DichotomySetup

open Classical in
/-- **Equation (1) of [Fortnow2026] for a problem in `PH`**: if `PH ⊆ P^{NP[1]}`, a problem in
`PH` is `p ⊕ s ∘ q` for polynomial-time `p` and `q`. -/
private theorem exists_xor_of_mem_PH (hPH : PH encBits ⊆ PWithOracleQueries 𝒮 (fun _ => 1) encBits)
    {α : Type} {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ PH enc) :
    ∃ (p : α → Bool) (q : α → Str), ComputableInPolyTime p enc encBool ∧
      ComputableInPolyTime q enc encBits ∧
      ∀ a, a ∈ L ↔ xor (p a) (decide (q a ∈ 𝒮)) = true := by
  obtain ⟨k, hk⟩ := mem_PH.mp hL
  obtain ⟨O, hO, rfl⟩ := exists_mem_SigmaP_encBits_preimage hk
  obtain ⟨p, q, hp, hq, hiff⟩ := exists_xor_form (hPH (SigmaP_subset_PH k hO))
  have henc : ComputableInPolyTime (fun a => enc a) enc encBits := .of_eq fun _ => rfl
  exact ⟨fun a => p (enc a), fun a => q (enc a), hp.comp henc, hq.comp henc,
    fun a => hiff (enc a)⟩

open Classical in
/-- **The data of the proof exist** when `PH ⊆ P^{NP[1]}`. -/
private theorem nonempty_setup {E : Set Str} {V : Str × Str → Bool} (hE : E ∈ NP encBits)
    (hEs : ∀ u ∈ E, u ∉ 𝒮) (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    (hVc : ∀ u z, u ∉ 𝒮 → u ∉ E → z.length ≤ u.length → (V (u, z) = true ↔ z ∈ 𝒮))
    (hPH : PH encBits ⊆ PWithOracleQueries 𝒮 (fun _ => 1) encBits) : Nonempty DichotomySetup := by
  obtain ⟨pd, hpd, hpd_iff, hpd_ge⟩ := exists_pad (α := ℕ) (enc := encUnary) (m := fun n => n)
    ComputableInPolyTime.id'
  obtain ⟨P, hP⟩ := hpd.polyBounded_length.exists_polynomial
  have hpd_le : ∀ n z, z.length ≤ n →
      (pd (n, z)).length ≤ (P.comp (3 * Polynomial.X + 1)).eval n := by
    intro n z hz
    have h1 := hP (n, z)
    rw [encBits_apply] at h1
    refine h1.trans ?_
    rw [Polynomial.eval_comp]
    refine P.eval_mono ?_
    simp only [length_encProd, encUnary_apply, encBits_apply, List.length_replicate,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  have hS : ((𝒮 ∪ E)ᶜ : Set Str) ∈ PH encBits :=
    compl_mem_PH (NP_subset_PH (union_mem_NP image_SAT_mem_NP hE))
  have hL := firstLang_mem_PH hS (unary_eval (P.comp (3 * Polynomial.X + 1)))
  obtain ⟨p, q₀, hp, hq₀, hpq₀⟩ := exists_xor_of_mem_PH hPH hL
  obtain ⟨pd₁, hpd₁, hpd₁_iff, hpd₁_ge⟩ := exists_pad (α := ℕ × ℕ)
    (enc := encProd encUnary encUnary) (m := fun a => SAT.queryBound a.1)
    (by unfold SAT.queryBound; polytime)
  exact ⟨⟨E, V, P.comp (3 * Polynomial.X + 1), pd, p, fun a => pd₁ (a, q₀ a), hE, hEs, hV, hVc,
    hpd, fun a => hpd_iff a.1 a.2, fun a => hpd_ge a.1 a.2, hpd_le, hp,
    hpd₁.comp (ComputableInPolyTime.id'.prod hq₀), fun a => hpd₁_ge a (q₀ a),
    fun a => (hpq₀ a).trans (by rw [decide_eq_decide.mpr (hpd₁_iff a (q₀ a))])⟩⟩

/-- `PH ⊆ P^{NP[1]}` gives the two-queries hypothesis: `P^{NP[2]} ⊆ P^{NP} ⊆ Σ₂ ⊆ PH`. -/
private theorem twoQueryHypothesis_of_PH_subset
    (hPH : PH encBits ⊆ PWithOracleQueries 𝒮 (fun _ => 1) encBits) : TwoQueryHypothesis :=
  fun _ hL => hPH (SigmaP_subset_PH 2
    (PWithOracle_subset_SigmaP_two image_SAT_mem_NP (PWithOracleQueries_subset_PWithOracle hL)))

end Cslib.Complexity.TwoQueries

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity
open Cslib.BitString (decodeWord encodeWord decodeWord_encodeWord length_encodeWord)

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- **[Fortnow2026, Theorem 15, (a) ⇒ (b)] from `PH ⊆ P^{NP[1]}`.** If `PH ⊆ P^{NP[1]}`, there
are a search algorithm that returns satisfying assignments and a scaled proof system that cannot
both fail at any scale. The gap decoding data of Lemma 6 (`gap_decoding`) come from the
two-queries hypothesis, which `PH ⊆ P^{NP[1]}` implies. -/
theorem exists_finds_of_PH_subset
    (hPH : PH encBits ⊆ PWithOracleQueries 𝒮 (fun _ => 1) encBits) :
    ∃ d : Dichotomy, d.Finds := by
  obtain ⟨E, V, hE, hEs, hV, -, hVc⟩ := gap_decoding (twoQueryHypothesis_of_PH_subset hPH)
  exact (nonempty_setup hE hEs hV hVc hPH).elim fun Z => Z.exists_finds

end Cslib.Complexity.TwoQueries

end
