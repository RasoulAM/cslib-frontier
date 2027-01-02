/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ReadOnce
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Benaloh–Leichter Secret Sharing Step for Monotone Boolean Formulas

This module formalizes an intermediate algebraic and information-theoretic step after Benaloh and
Leichter (CRYPTO 1988) toward #5684 for constant-free positive Boolean formulas
(`PosFormula n` from `CslibFrontier.Computability.Circuit.Boolean.ReadOnce`, whose parties are
`Fin n`) over an additive commutative group `G`, pending primary-source verification and
registration rather than claiming the finished cited endpoint.

Given a constant-free positive formula `F : PosFormula n` and secret `secret : G`:
* At an input leaf `.var i`, party `i` receives `secret` directly (zero random elements).
* At a disjunction `.or L R`, the same `secret` is shared independently under `L` and `R` (zero
  fresh random elements).
* At a conjunction `.and L R`, a mask `g : G` is chosen and `g` is shared under `L` while
  `secret - g` is shared under `R` (one random element `g`).

Consequently, each party `p : Fin n` holds exactly `F.partyLeafCount p` elements of `G` (at most
`1` when `F.IsReadOnce`), the total share vector across all parties has size `F.leafSize`, and
total randomness has size `F.numAnd` — in contrast to
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Generic.lean` (Construction 22.1),
where party `i`'s share carries one group element per authorized coalition containing `i`
(exponential in `n` even for a disjunction of `n` parties).

Over finite `G`, `uniformOfFintype (Randomness G F) ∈ SourceClass.translationInvariant (Randomness
G F)`, and `uniformScheme` instantiates the construction with uniform randomness. When `G` is
infinite and `F.numAnd ≥ 1`, `SourceClass.translationInvariant (Randomness G F) = ∅` (cf.
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Sources.lean`), so privacy
(`viewDist_eq_of_not_authorized` and `(scheme F G).view_indist`) holds vacuously there and only
correctness is nontrivial.

## Main definitions

* `Cslib.Circuits.Boolean.PosFormula.partyLeafCount`: number of occurrences of party `p` at the
  leaves of `F`.
* `Cslib.Circuits.Boolean.PosFormula.accessStructure`: monotone `AccessStructure (Fin n)`
  associated to `F` via `AccessStructure.ofSets`, `AccessStructure.inter`, and
  `AccessStructure.union`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.Randomness`: coin-tree of `F.numAnd`
  elements of `G`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.Share`: party `p`'s share tree for `F`
  over `G`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.share`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct?`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct`: deterministic sharing and
  recursive formula reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.scheme`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.uniformScheme`: intermediate
  `AccessScheme` instances over `SourceClass.translationInvariant` and `{uniformOfFintype}` (with
  `@[simp]` access equations `scheme_access` and `uniformScheme_access`).

## Main results

* `Cslib.Circuits.Boolean.PosFormula.sum_partyLeafCount`: party leaf counts sum to `F.leafSize`.
* `Cslib.Circuits.Boolean.PosFormula.IsReadOnce.partyLeafCount_le_one`: read-once formulas assign
  each party at most one leaf.
* `Cslib.Circuits.Boolean.PosFormula.authorized_accessStructure_iff`: coalition `S` is authorized
  iff `F.eval (fun i => decide (i ∈ S)) = true`.
* `Cslib.Circuits.Boolean.PosFormula.not_authorized_accessStructure_empty`: no positive Boolean
  formula authorizes `∅`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.shareEquiv`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.randomnessEquiv`: exact share-count and
  randomness-count equivalences (`F.partyLeafCount p` and `F.numAnd`).
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.card_randomness`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.card_share`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.card_pi_share`: finite-group
  cardinalities `|G| ^ F.numAnd`, `|G| ^ F.partyLeafCount p`, and `|G| ^ F.leafSize`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.share_add`: additive homomorphism of
  sharing in the randomness and secret.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct?_eq_none_of_eval_false`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct?_share_of_eval_true`: exact
  reconstruction on authorized coalitions and unconditional failure (`none`) on unauthorized
  coalitions.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct_share`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct_share_add`: total
  reconstruction correctness and additive homomorphism on authorized coalitions.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.viewDist_eq_of_not_authorized`: exact
  `PMF` perfect privacy over any `P ∈ SourceClass.translationInvariant (Randomness G F)`
  (vacuous when `G` is infinite and `F.numAnd ≥ 1`).

## Scope

* **Intermediate step toward #5684:** This module captures the algebraic core for constant-free
  binary `.and`/`.or` `PosFormula n` over `[AddCommGroup G]`; no primary-source section,
  theorem, or page locators are claimed (`references.bib` and `register_result` entries remain
  pending primary-source verification), and Benaloh and Leichter's threshold-gate generalization
  over `ℤ_m` is not formalized here.
* **Empty coalition & infinite groups:** Constant formulas (`.const true` would authorize `∅`,
  precluding perfect correctness over a nontrivial secret space; see
  `not_perfectlyCorrect_of_authorized_empty` in
  `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Recognition.lean`) are excluded
  by `PosFormula`. When `G` is infinite and `F.numAnd ≥ 1`,
  `SourceClass.translationInvariant (Randomness G F) = ∅`, so privacy holds vacuously while
  correctness holds for every randomness tree.
* **Efficiency out of scope:** Explicit Word-RAM, multi-tape Turing machine, or circuit complexity
  bounds for sharing and reconstruction are not formalized here.

## References

* Josh Benaloh and Jerry Leichter, *Generalized Secret Sharing and Monotone Functions*, CRYPTO
  1988, LNCS 403, pp. 27–35.
-/

public section

namespace Cslib.Circuits.Boolean

namespace PosFormula

open Cslib.Crypto.Protocols.SecretSharing

variable {n : ℕ}

/-- Number of leaves labelled by variable `p` in a positive Boolean formula `F`. -/
@[expose] def partyLeafCount (p : Fin n) : PosFormula n → ℕ
  | .var i => if i = p then 1 else 0
  | .and L R => L.partyLeafCount p + R.partyLeafCount p
  | .or L R => L.partyLeafCount p + R.partyLeafCount p

/-- Party leaf counts vanish outside `F.leafSupport`. -/
private theorem partyLeafCount_eq_zero_of_not_mem_leafSupport {p : Fin n} :
    ∀ {F : PosFormula n}, p ∉ F.leafSupport → F.partyLeafCount p = 0
  | .var i, hp => by simpa [partyLeafCount, leafSupport_var, eq_comm] using hp
  | .and L R, hp | .or L R, hp => by
      simp_all [partyLeafCount, partyLeafCount_eq_zero_of_not_mem_leafSupport]

/-- In a read-once formula, every party occurs at most once at a leaf. -/
theorem IsReadOnce.partyLeafCount_le_one (p : Fin n) :
    ∀ {F : PosFormula n}, F.IsReadOnce → F.partyLeafCount p ≤ 1
  | .var i, _ => by by_cases h : i = p <;> simp [partyLeafCount, h]
  | .and L R, h | .or L R, h => by
      simp only [isReadOnce_and, isReadOnce_or, partyLeafCount] at h ⊢
      by_cases hp : p ∈ L.leafSupport
      · simpa [partyLeafCount_eq_zero_of_not_mem_leafSupport (Finset.disjoint_left.mp h.2.2 hp)]
          using IsReadOnce.partyLeafCount_le_one p h.1
      · simpa [partyLeafCount_eq_zero_of_not_mem_leafSupport hp] using
          IsReadOnce.partyLeafCount_le_one p h.2.1

/-- Summing party leaf occurrences over all `p : Fin n` yields the total leaf count `F.leafSize`. -/
theorem sum_partyLeafCount : ∀ F : PosFormula n, ∑ p : Fin n, F.partyLeafCount p = F.leafSize := by
  intro F
  induction F <;>
    simp_all [partyLeafCount, leafSize_var, leafSize_and, leafSize_or, Finset.sum_add_distrib]

/-- The monotone `AccessStructure` defined by a positive Boolean formula `F`. -/
@[expose] def accessStructure : PosFormula n → AccessStructure (Fin n)
  | .var i => AccessStructure.ofSets {{i}}
  | .and L R => L.accessStructure.inter R.accessStructure
  | .or L R => L.accessStructure.union R.accessStructure

/-- Coalition `S` is authorized under `F.accessStructure` iff `F` evaluates to `true` on the
characteristic indicator of `S`. -/
@[simp]
theorem authorized_accessStructure_iff :
    ∀ (F : PosFormula n) (S : Finset (Fin n)),
      F.accessStructure.authorized S ↔ F.eval (fun i => decide (i ∈ S)) = true := by
  intro F S
  induction F <;> simp_all [accessStructure]

/-- No positive Boolean formula authorizes the empty coalition. -/
theorem not_authorized_accessStructure_empty :
    ∀ F : PosFormula n, ¬ F.accessStructure.authorized ∅ := by
  intro F
  induction F <;> simp_all [accessStructure]

end PosFormula

end Cslib.Circuits.Boolean

namespace Cslib.Crypto.Protocols.SecretSharing

namespace BenalohLeichter

open Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF

universe u

section Core

variable {n : ℕ}

/-- Randomness consumed by Benaloh–Leichter sharing on `F`: one element of `G` per `and` gate. -/
@[expose] def Randomness (G : Type u) : PosFormula n → Type u
  | .var _ => PUnit
  | .and L R => G × Randomness G L × Randomness G R
  | .or L R => Randomness G L × Randomness G R

/-- Share tree held by party `p : Fin n` for formula `F` over secret group `G`: one `G` value
at each leaf belonging to `p`, and nothing (`PLift (i = p) → G` is subsingleton for `i ≠ p`) at
leaves belonging to other parties. -/
@[expose] def Share (G : Type u) (p : Fin n) : PosFormula n → Type u
  | .var i => PLift (i = p) → G
  | .and L R => Share G p L × Share G p R
  | .or L R => Share G p L × Share G p R

instance randomnessAddCommGroup {G : Type u} [AddCommGroup G] :
    (F : PosFormula n) → AddCommGroup (Randomness G F)
  | .var _ => inferInstanceAs (AddCommGroup PUnit)
  | .and L R =>
      @Prod.instAddCommGroup G (Randomness G L × Randomness G R) _
        (@Prod.instAddCommGroup (Randomness G L) (Randomness G R)
          (randomnessAddCommGroup L) (randomnessAddCommGroup R))
  | .or L R =>
      @Prod.instAddCommGroup (Randomness G L) (Randomness G R)
        (randomnessAddCommGroup L) (randomnessAddCommGroup R)

instance shareAddCommGroup {G : Type u} [AddCommGroup G] {p : Fin n} :
    (F : PosFormula n) → AddCommGroup (Share G p F)
  | .var i => @Pi.addCommGroup (PLift (i = p)) (fun _ => G) _
  | .and L R =>
      @Prod.instAddCommGroup (Share G p L) (Share G p R)
        (shareAddCommGroup L) (shareAddCommGroup R)
  | .or L R =>
      @Prod.instAddCommGroup (Share G p L) (Share G p R)
        (shareAddCommGroup L) (shareAddCommGroup R)

private def finArrowProdEquiv {A B G : Type u} {m₁ m₂ : ℕ}
    (eA : A ≃ (Fin m₁ → G)) (eB : B ≃ (Fin m₂ → G)) :
    (A × B) ≃ (Fin (m₁ + m₂) → G) :=
  ((Equiv.prodCongr eA eB).trans
    (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) G).symm).trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl G))

private def randomnessToArray {G : Type u} :
    {F : PosFormula n} → Randomness G F → Array G → Array G
  | .var _, _, acc => acc
  | .and _ _, (g, rL, rR), acc => randomnessToArray rR (randomnessToArray rL (acc.push g))
  | .or _ _, (rL, rR), acc => randomnessToArray rR (randomnessToArray rL acc)

private def randomnessToList {G : Type u} : {F : PosFormula n} → Randomness G F → List G
  | .var _, _ => []
  | .and _ _, (g, rL, rR) => g :: (randomnessToList rL ++ randomnessToList rR)
  | .or _ _, (rL, rR) => randomnessToList rL ++ randomnessToList rR

private theorem length_randomnessToList {G : Type u} :
    ∀ {F : PosFormula n} (r : Randomness G F), (randomnessToList r).length = F.numAnd
  | .var _, _ => rfl
  | .and _ _, (_, rL, rR) => by
      simp only [randomnessToList, List.length_cons, List.length_append, length_randomnessToList,
        PosFormula.numAnd_and]
  | .or _ _, (rL, rR) => by
      simp only [randomnessToList, List.length_append, length_randomnessToList,
        PosFormula.numAnd_or]

private theorem toList_randomnessToArray {G : Type u} :
    ∀ {F : PosFormula n} (r : Randomness G F) (acc : Array G),
      (randomnessToArray r acc).toList = acc.toList ++ randomnessToList r
  | .var _, _, _ => by simp [randomnessToArray, randomnessToList]
  | .and _ _, (_, rL, rR), acc => by
      simp [randomnessToArray, randomnessToList, toList_randomnessToArray, List.append_assoc]
  | .or _ _, (rL, rR), acc => by
      simp [randomnessToArray, randomnessToList, toList_randomnessToArray, List.append_assoc]

private theorem randomnessToList_injective {G : Type u} :
    ∀ {F : PosFormula n} {r₁ r₂ : Randomness G F},
      randomnessToList r₁ = randomnessToList r₂ → r₁ = r₂
  | .var _, PUnit.unit, PUnit.unit, _ => rfl
  | .and _ _, (_, rL₁, rR₁), (_, rL₂, rR₂), h => by
      simp only [randomnessToList, List.cons.injEq] at h
      have hlen : (randomnessToList rL₁).length = (randomnessToList rL₂).length := by
        rw [length_randomnessToList, length_randomnessToList]
      obtain ⟨hL, hR⟩ := List.append_inj h.2 hlen
      exact Prod.ext h.1 (Prod.ext (randomnessToList_injective hL) (randomnessToList_injective hR))
  | .or _ _, (rL₁, rR₁), (rL₂, rR₂), h => by
      simp only [randomnessToList] at h
      have hlen : (randomnessToList rL₁).length = (randomnessToList rL₂).length := by
        rw [length_randomnessToList, length_randomnessToList]
      obtain ⟨hL, hR⟩ := List.append_inj h hlen
      exact Prod.ext (randomnessToList_injective hL) (randomnessToList_injective hR)

private theorem randBound_head {L R : PosFormula n} {off m : ℕ}
    (hle : off + (PosFormula.and L R).numAnd ≤ m) : off < m := by
  have := PosFormula.numAnd_and L R
  omega

private theorem randBound_andLeft {L R : PosFormula n} {off m : ℕ}
    (hle : off + (PosFormula.and L R).numAnd ≤ m) : off + 1 + L.numAnd ≤ m := by
  have := PosFormula.numAnd_and L R
  omega

private theorem randBound_andRight {L R : PosFormula n} {off off₁ m : ℕ}
    (hle : off + (PosFormula.and L R).numAnd ≤ m) (h₁ : off₁ = off + 1 + L.numAnd) :
    off₁ + R.numAnd ≤ m := by
  have := PosFormula.numAnd_and L R
  omega

private theorem randBound_andEnd {L R : PosFormula n} {off off₁ off₂ : ℕ}
    (h₁ : off₁ = off + 1 + L.numAnd) (h₂ : off₂ = off₁ + R.numAnd) :
    off₂ = off + (PosFormula.and L R).numAnd := by
  have := PosFormula.numAnd_and L R
  omega

private theorem randBound_orLeft {L R : PosFormula n} {off m : ℕ}
    (hle : off + (PosFormula.or L R).numAnd ≤ m) : off + L.numAnd ≤ m := by
  have := PosFormula.numAnd_or L R
  omega

private theorem randBound_orRight {L R : PosFormula n} {off off₁ m : ℕ}
    (hle : off + (PosFormula.or L R).numAnd ≤ m) (h₁ : off₁ = off + L.numAnd) :
    off₁ + R.numAnd ≤ m := by
  have := PosFormula.numAnd_or L R
  omega

private theorem randBound_orEnd {L R : PosFormula n} {off off₁ off₂ : ℕ}
    (h₁ : off₁ = off + L.numAnd) (h₂ : off₂ = off₁ + R.numAnd) :
    off₂ = off + (PosFormula.or L R).numAnd := by
  have := PosFormula.numAnd_or L R
  omega

private def randomnessOfFnAux {G : Type u} {m : ℕ} (f : Fin m → G) :
    (F : PosFormula n) → (off : ℕ) → off + F.numAnd ≤ m →
      Randomness G F × { k : ℕ // k = off + F.numAnd }
  | .var _, off, _ => (PUnit.unit, ⟨off, by simp⟩)
  | .and L R, off, hle =>
      let g := f ⟨off, randBound_head hle⟩
      match randomnessOfFnAux f L (off + 1) (randBound_andLeft hle) with
      | (rL, ⟨off₁, h₁⟩) =>
        match randomnessOfFnAux f R off₁ (randBound_andRight hle h₁) with
        | (rR, ⟨off₂, h₂⟩) => ((g, rL, rR), ⟨off₂, randBound_andEnd h₁ h₂⟩)
  | .or L R, off, hle =>
      match randomnessOfFnAux f L off (randBound_orLeft hle) with
      | (rL, ⟨off₁, h₁⟩) =>
        match randomnessOfFnAux f R off₁ (randBound_orRight hle h₁) with
        | (rR, ⟨off₂, h₂⟩) => ((rL, rR), ⟨off₂, randBound_orEnd h₁ h₂⟩)

private theorem toList_randomnessOfFnAux {G : Type u} {m : ℕ} (f : Fin m → G) :
    ∀ (F : PosFormula n) (off : ℕ) (hle : off + F.numAnd ≤ m),
      randomnessToList (randomnessOfFnAux f F off hle).1 =
        List.ofFn fun k : Fin F.numAnd => f ⟨off + k.val, by omega⟩
  | .var _, _, _ => rfl
  | .and L R, off, hle => by
      dsimp only [randomnessOfFnAux]
      generalize hL : randomnessOfFnAux f L (off + 1) (randBound_andLeft hle) = pL
      rcases pL with ⟨rL, ⟨off₁, h₁⟩⟩
      generalize hR : randomnessOfFnAux f R off₁ (randBound_andRight hle h₁) = pR
      rcases pR with ⟨rR, ⟨off₂, h₂⟩⟩
      have ihL := toList_randomnessOfFnAux f L (off + 1) (randBound_andLeft hle)
      have ihR := toList_randomnessOfFnAux f R off₁ (randBound_andRight hle h₁)
      rw [hL] at ihL
      rw [hR] at ihR
      apply List.ext_getElem
      · simp [randomnessToList, ihL, ihR, PosFormula.numAnd_and]
      · intro i hi₁ hi₂
        simp only [randomnessToList, ihL, ihR, List.getElem_ofFn]
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
        | succ j =>
            simp only [List.getElem_cons_succ, List.getElem_append, List.length_ofFn,
              List.getElem_ofFn]
            split_ifs with hj
            · congr 1
              apply Fin.ext
              dsimp only
              omega
            · congr 1
              apply Fin.ext
              dsimp only
              omega
  | .or L R, off, hle => by
      dsimp only [randomnessOfFnAux]
      generalize hL : randomnessOfFnAux f L off (randBound_orLeft hle) = pL
      rcases pL with ⟨rL, ⟨off₁, h₁⟩⟩
      generalize hR : randomnessOfFnAux f R off₁ (randBound_orRight hle h₁) = pR
      rcases pR with ⟨rR, ⟨off₂, h₂⟩⟩
      have ihL := toList_randomnessOfFnAux f L off (randBound_orLeft hle)
      have ihR := toList_randomnessOfFnAux f R off₁ (randBound_orRight hle h₁)
      rw [hL] at ihL
      rw [hR] at ihR
      apply List.ext_getElem
      · simp [randomnessToList, ihL, ihR, PosFormula.numAnd_or]
      · intro i hi₁ hi₂
        simp only [randomnessToList, ihL, ihR, List.getElem_append, List.length_ofFn,
          List.getElem_ofFn]
        split_ifs with hi
        · rfl
        · congr 1
          apply Fin.ext
          dsimp only
          omega

@[noinline]
private def stageCompose {α β γ : Type u} (f : α → β) (g : β → γ) : α → γ :=
  fun x => g (f x)

private def randomnessToVector {G : Type u} (F : PosFormula n) (r : Randomness G F) :
    Vector G F.numAnd :=
  let arr := randomnessToArray r (Array.emptyWithCapacity F.numAnd)
  have hsize : arr.size = F.numAnd := by
    rw [← Array.length_toList, toList_randomnessToArray]
    simp [length_randomnessToList]
  ⟨arr, hsize⟩

private theorem stageCompose_randomnessToVector_get {G : Type u} (F : PosFormula n)
    (r : Randomness G F) (i : Fin F.numAnd) :
    stageCompose (randomnessToVector F) (fun v (j : Fin F.numAnd) => v[j.val]) r i =
      (randomnessToList r)[i.val]'(by
        rw [length_randomnessToList]
        exact i.isLt) := by
  dsimp only [stageCompose, randomnessToVector]
  have hlist : (randomnessToArray r (Array.emptyWithCapacity F.numAnd)).toList =
      randomnessToList r := by
    rw [toList_randomnessToArray]
    simp
  change (randomnessToArray r (Array.emptyWithCapacity F.numAnd))[i.val]'_ = _
  rw [← Array.getElem_toList]
  simp only [hlist]

/-- Exact equivalence between `Randomness G F` and `Fin F.numAnd → G`, flattening the `and`-gate
randomness tree in linear time into a pre-allocated `Array` for `O(1)` coordinate lookups. -/
def randomnessEquiv (G : Type u) (F : PosFormula n) : Randomness G F ≃ (Fin F.numAnd → G) where
  toFun := stageCompose (randomnessToVector F) fun v i => v[i.val]
  invFun f := (randomnessOfFnAux f F 0 (Nat.zero_add F.numAnd).le).1
  left_inv r := by
    apply randomnessToList_injective
    rw [toList_randomnessOfFnAux]
    apply List.ext_getElem
    · rw [List.length_ofFn, length_randomnessToList]
    · intro i _ _
      simp only [List.getElem_ofFn, Nat.zero_add, stageCompose_randomnessToVector_get]
  right_inv f := funext fun i => by
    simp only [stageCompose_randomnessToVector_get, toList_randomnessOfFnAux, List.getElem_ofFn,
      Nat.zero_add, Fin.eta]

private theorem ofFn_randomnessEquiv_eq_toList {G : Type u} (F : PosFormula n)
    (r : Randomness G F) :
    List.ofFn (randomnessEquiv G F r) = randomnessToList r := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_randomnessToList]
  · intro i _ _
    simp only [List.getElem_ofFn, randomnessEquiv, Equiv.coe_fn_mk,
      stageCompose_randomnessToVector_get]

/-- Flattening randomness at a variable leaf via `randomnessEquiv` yields the empty list. -/
theorem ofFn_randomnessEquiv_var {G : Type u} (i : Fin n) (r : Randomness G (.var i)) :
    List.ofFn (randomnessEquiv G (.var i) r) = [] := by
  rw [ofFn_randomnessEquiv_eq_toList]
  rfl

/-- Flattening randomness at an `and` gate via `randomnessEquiv` preserves preorder traversal:
the gate's randomness `g`, followed by the left and right subtrees. -/
theorem ofFn_randomnessEquiv_and {G : Type u} (L R : PosFormula n)
    (g : G) (rL : Randomness G L) (rR : Randomness G R) :
    List.ofFn (randomnessEquiv G (.and L R) (g, rL, rR)) =
      g :: (List.ofFn (randomnessEquiv G L rL) ++ List.ofFn (randomnessEquiv G R rR)) := by
  rw [ofFn_randomnessEquiv_eq_toList (F := .and L R) (g, rL, rR),
    ofFn_randomnessEquiv_eq_toList L rL, ofFn_randomnessEquiv_eq_toList R rR]
  rfl

/-- Flattening randomness at an `or` gate via `randomnessEquiv` concatenates the left and right
subtree flattenings. -/
theorem ofFn_randomnessEquiv_or {G : Type u} (L R : PosFormula n)
    (rL : Randomness G L) (rR : Randomness G R) :
    List.ofFn (randomnessEquiv G (.or L R) (rL, rR)) =
      List.ofFn (randomnessEquiv G L rL) ++ List.ofFn (randomnessEquiv G R rR) := by
  rw [ofFn_randomnessEquiv_eq_toList (F := .or L R) (rL, rR),
    ofFn_randomnessEquiv_eq_toList L rL, ofFn_randomnessEquiv_eq_toList R rR]
  rfl

instance randomnessFintype {G : Type u} [Fintype G] (F : PosFormula n) :
    Fintype (Randomness G F) :=
  Fintype.ofEquiv (Fin F.numAnd → G) (randomnessEquiv G F).symm

/-- Number of elements of `Randomness G F` for finite `G`. -/
theorem card_randomness (G : Type u) [Fintype G] (F : PosFormula n) :
    Fintype.card (Randomness G F) = Fintype.card G ^ F.numAnd := by
  rw [Fintype.card_congr (randomnessEquiv G F), Fintype.card_fun, Fintype.card_fin]

/-- Exact equivalence between party `p`'s share `Share G p F` and `Fin (F.partyLeafCount p) → G`. -/
def shareEquiv (G : Type u) :
    (F : PosFormula n) → (p : Fin n) → Share G p F ≃ (Fin (F.partyLeafCount p) → G)
  | .var i, p =>
      if h : i = p then
        have hcnt : PosFormula.partyLeafCount p (.var i) = 1 := by
          simp [PosFormula.partyLeafCount, h]
        let e0 : Share G p (.var i) ≃ (Fin 1 → G) :=
          { toFun := fun f _ => f ⟨h⟩
            invFun := fun g _ => g 0
            left_inv := fun f => funext fun x => congrArg f (Subsingleton.elim x ⟨h⟩)
            right_inv := fun g => funext fun k => congrArg g (Subsingleton.elim 0 k) }
        e0.trans
          { toFun := fun g k => g (k.cast hcnt)
            invFun := fun g k => g (k.cast hcnt.symm)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      else
        have hcnt : PosFormula.partyLeafCount p (.var i) = 0 := by
          simp [PosFormula.partyLeafCount, h]
        { toFun := fun _ k => Fin.elim0 (k.cast hcnt)
          invFun := fun _ ⟨hp⟩ => absurd hp h
          left_inv := fun _ => funext fun ⟨hp⟩ => absurd hp h
          right_inv := fun _ => funext fun k => Fin.elim0 (k.cast hcnt) }
  | .and L R, p | .or L R, p => finArrowProdEquiv (shareEquiv G L p) (shareEquiv G R p)

instance shareFintype {G : Type u} [Fintype G] {p : Fin n} (F : PosFormula n) :
    Fintype (Share G p F) :=
  Fintype.ofEquiv (Fin (F.partyLeafCount p) → G) (shareEquiv G F p).symm

/-- Number of elements of party `p`'s share space for finite `G`. -/
theorem card_share (G : Type u) [Fintype G] (F : PosFormula n) (p : Fin n) :
    Fintype.card (Share G p F) = Fintype.card G ^ F.partyLeafCount p := by
  rw [Fintype.card_congr (shareEquiv G F p), Fintype.card_fun, Fintype.card_fin]

/-- Total number of distinct share profiles across all parties equals `|G| ^ F.leafSize`. -/
theorem card_pi_share (G : Type u) [Fintype G] (F : PosFormula n) :
    Fintype.card ((p : Fin n) → Share G p F) = Fintype.card G ^ F.leafSize := by
  simp [Fintype.card_pi, card_share, Finset.prod_pow_eq_pow_sum, PosFormula.sum_partyLeafCount]

/-- Deterministic Benaloh–Leichter-style sharing map: given randomness `r : Randomness G F`,
`secret : G`, and party `p : Fin n`, returns party `p`'s share tree. -/
@[expose] def share {G : Type u} [AddCommGroup G] :
    {F : PosFormula n} → Randomness G F → G → (p : Fin n) → Share G p F
  | .var _, _, secret, _ => fun _ => secret
  | .and _ _, (g, rL, rR), secret, p => (share rL g p, share rR (secret - g) p)
  | .or _ _, (rL, rR), secret, p => (share rL secret p, share rR secret p)

/-- Sharing is additively homomorphic in the randomness and secret. -/
theorem share_add {G : Type u} [AddCommGroup G] :
    ∀ {F : PosFormula n} (r₁ r₂ : Randomness G F) (secret₁ secret₂ : G) (p : Fin n),
      share (F := F) (r₁ + r₂) (secret₁ + secret₂) p =
        share (F := F) r₁ secret₁ p + share (F := F) r₂ secret₂ p
  | .var _, _, _, _, _, _ => rfl
  | .and _ R, ⟨g₁, rL₁, rR₁⟩, ⟨g₂, rL₂, rR₂⟩, s₁, s₂, p =>
      Prod.ext (share_add rL₁ rL₂ g₁ g₂ p)
        (show share (F := R) (rR₁ + rR₂) (s₁ + s₂ - (g₁ + g₂)) p = _ from
          (show s₁ - g₁ + (s₂ - g₂) = s₁ + s₂ - (g₁ + g₂) by abel) ▸
            share_add rR₁ rR₂ (s₁ - g₁) (s₂ - g₂) p)
  | .or _ _, ⟨rL₁, rR₁⟩, ⟨rL₂, rR₂⟩, s₁, s₂, p =>
      Prod.ext (share_add rL₁ rL₂ s₁ s₂ p) (share_add rR₁ rR₂ s₁ s₂ p)

private theorem share_zero {G : Type u} [AddCommGroup G] (F : PosFormula n) (p : Fin n) :
    share (F := F) (0 : Randomness G F) 0 p = 0 := by
  simpa using (share_add (G := G) (F := F) 0 0 0 0 p).symm

/-- Partial recursive Benaloh–Leichter-style reconstruction for a coalition `S`: returns
`some secret` when `S` satisfies the formula, and `none` otherwise. -/
@[expose] def reconstruct? {G : Type u} [AddCommGroup G] :
    (F : PosFormula n) → (S : Finset (Fin n)) → ((p : S) → Share G p.val F) → Option G
  | .var i, S, v =>
      if hi : i ∈ S then some (v ⟨i, hi⟩ ⟨rfl⟩) else none
  | .and L R, S, v =>
      match reconstruct? L S (fun p => (v p).fst), reconstruct? R S (fun p => (v p).snd) with
      | some a, some b => some (a + b)
      | _, _ => none
  | .or L R, S, v =>
      match reconstruct? L S (fun p => (v p).fst) with
      | some a => some a
      | none => reconstruct? R S (fun p => (v p).snd)

/-- On any coalition where `F` evaluates to `false`, `reconstruct?` returns `none` unconditionally
for every coalitional view `v`. -/
theorem reconstruct?_eq_none_of_eval_false {G : Type u} [AddCommGroup G] :
    ∀ (F : PosFormula n) (S : Finset (Fin n)),
      F.eval (fun i => decide (i ∈ S)) = false →
      ∀ v : (p : S) → Share G p.val F, reconstruct? F S v = none
  | .var _, _, _, _ => by simp_all [reconstruct?]
  | .and L R, S, h, _ => by
      rcases Bool.and_eq_false_iff.mp h with h | h <;>
        simp [reconstruct?, reconstruct?_eq_none_of_eval_false _ S h]
  | .or L R, S, _, _ => by
      simp_all [reconstruct?, reconstruct?_eq_none_of_eval_false L S,
        reconstruct?_eq_none_of_eval_false R S]

/-- On any authorized coalition `S`, `reconstruct?` recovers `secret` from the honest shares for
every randomness tree `r`. -/
theorem reconstruct?_share_of_eval_true {G : Type u} [AddCommGroup G] :
    ∀ (F : PosFormula n) (S : Finset (Fin n)),
      F.eval (fun i => decide (i ∈ S)) = true →
      ∀ (r : Randomness G F) (secret : G),
        reconstruct? F S (fun p => share r secret p.val) = some secret
  | .var _, _, _, _, _ => by simp_all [reconstruct?, share]
  | .and L R, S, _, ⟨g, rL, rR⟩, _ => by
      simp_all [reconstruct?, share, reconstruct?_share_of_eval_true L S,
        reconstruct?_share_of_eval_true R S]
  | .or L R, S, _, ⟨rL, rR⟩, _ => by
      cases hL : L.eval (fun i => decide (i ∈ S)) <;>
        simp_all [reconstruct?, share, reconstruct?_eq_none_of_eval_false L S,
          reconstruct?_share_of_eval_true L S, reconstruct?_share_of_eval_true R S]

/-- Total reconstruction combiner returning `0` when `reconstruct?` returns `none`, for
`AccessScheme` compatibility. -/
@[expose] def reconstruct {G : Type u} [AddCommGroup G] (F : PosFormula n) (S : Finset (Fin n))
    (v : (p : S) → Share G p.val F) : G :=
  (reconstruct? F S v).getD 0

/-- Intermediate Benaloh–Leichter step after CRYPTO 1988 (#5684): total reconstruction recovers
`secret` on every authorized coalition for every randomness tree `r`. -/
theorem reconstruct_share {G : Type u} [AddCommGroup G] {F : PosFormula n} {S : Finset (Fin n)}
    (hS : F.accessStructure.authorized S) (r : Randomness G F) (secret : G) :
    reconstruct F S (fun p => share r secret p.val) = secret := by
  simp [reconstruct,
    reconstruct?_share_of_eval_true F S ((PosFormula.authorized_accessStructure_iff F S).mp hS)]

/-- Additive reconstruction: reconstructing the pointwise sum of two authorized shares recovers
`secret₁ + secret₂`. -/
theorem reconstruct_share_add {G : Type u} [AddCommGroup G] {F : PosFormula n} {S : Finset (Fin n)}
    (hS : F.accessStructure.authorized S) (r₁ r₂ : Randomness G F) (secret₁ secret₂ : G) :
    reconstruct F S (fun p => share r₁ secret₁ p.val + share r₂ secret₂ p.val) =
      secret₁ + secret₂ := by
  simpa only [← share_add] using reconstruct_share hS (r₁ + r₂) (secret₁ + secret₂)

private theorem exists_randomness_null {G : Type u} [AddCommGroup G] :
    ∀ (F : PosFormula n) (S : Finset (Fin n)),
      F.eval (fun i => decide (i ∈ S)) = false →
      ∀ Δ : G, ∃ δ : Randomness G F, ∀ p ∈ S, share (F := F) δ Δ p = 0
  | .var _, _, _, _ => ⟨PUnit.unit, fun _ _ => funext fun ⟨_⟩ => by simp_all⟩
  | .or L R, S, h, Δ => by
      obtain ⟨δL, hL⟩ := exists_randomness_null L S (Bool.or_eq_false_iff.mp h).1 Δ
      obtain ⟨δR, hR⟩ := exists_randomness_null R S (Bool.or_eq_false_iff.mp h).2 Δ
      exact ⟨(δL, δR), fun p hp => Prod.ext (hL p hp) (hR p hp)⟩
  | .and L R, S, h, Δ => by
      rcases Bool.and_eq_false_iff.mp h with hL | hR
      · obtain ⟨δL, hδL⟩ := exists_randomness_null L S hL Δ
        exact ⟨(Δ, δL, 0), fun p hp => Prod.ext (hδL p hp)
          (show share (F := R) 0 (Δ - Δ) p = 0 from (sub_self Δ).symm ▸ share_zero R p)⟩
      · obtain ⟨δR, hδR⟩ := exists_randomness_null R S hR Δ
        exact ⟨(0, 0, δR), fun p hp => Prod.ext (share_zero L p)
          (show share (F := R) δR (Δ - 0) p = 0 from (sub_zero Δ).symm ▸ hδR p hp)⟩

/-- Intermediate Benaloh–Leichter step after CRYPTO 1988 (#5684): exact `PMF` perfect privacy
under any translation-invariant randomness distribution
`P ∈ SourceClass.translationInvariant (Randomness G F)`. When `G` is infinite and `F.numAnd ≥ 1`,
`SourceClass.translationInvariant (Randomness G F) = ∅` (cf.
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Sources.lean`), so privacy holds
vacuously and only correctness holds nontrivially. -/
theorem viewDist_eq_of_not_authorized {G : Type u} [AddCommGroup G] (F : PosFormula n)
    {P : PMF (Randomness G F)} (hP : P ∈ SourceClass.translationInvariant (Randomness G F))
    {S : Finset (Fin n)} (hS : ¬ F.accessStructure.authorized S) (secret₀ secret₁ : G) :
    AccessStructure.viewDistOf P (share (F := F)) S secret₀ =
      AccessStructure.viewDistOf P (share (F := F)) S secret₁ := by
  obtain ⟨δ, hδ⟩ := exists_randomness_null F S (by simpa using hS) (secret₁ - secret₀)
  refine AccessStructure.viewDistOf_eq_of_map_add_eq (hP δ) fun r => funext fun p => ?_
  rw [show secret₁ = secret₀ + (secret₁ - secret₀) by abel, share_add, hδ p.val p.property,
    add_zero]

/-- Intermediate Benaloh–Leichter secret-sharing step for `F` packaged as an `AccessScheme` over
`SourceClass.translationInvariant (Randomness G F)`. Over finite `G`,
`SourceClass.translationInvariant (Randomness G F) = {uniformOfFintype}`; when `G` is infinite and
`F.numAnd ≥ 1`, `SourceClass.translationInvariant (Randomness G F) = ∅` (cf.
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Sources.lean`), so privacy
(`view_indist`) holds vacuously and only correctness holds nontrivially. Use `uniformScheme` over
finite `G`. -/
@[expose] noncomputable def scheme (F : PosFormula n) (G : Type u) [AddCommGroup G] :
    AccessScheme G (Randomness G F) (Fin n) (fun p => Share G p F) where
  access := F.accessStructure
  sources := SourceClass.translationInvariant (Randomness G F)
  share := share (F := F)
  reconstruct := reconstruct F
  correct r secret _ hS := reconstruct_share hS r secret
  view_indist _ hP _ hS := viewDist_eq_of_not_authorized F hP hS

/-- Canonical finite-group `AccessScheme` instance for Benaloh–Leichter secret sharing under uniform
randomness `uniformOfFintype (Randomness G F)`. -/
@[expose] noncomputable def uniformScheme (F : PosFormula n) (G : Type u)
    [AddCommGroup G] [Fintype G] :
    AccessScheme G (Randomness G F) (Fin n) (fun p => Share G p F) :=
  (scheme F G).monoSources
    (Set.singleton_subset_iff.mpr
      (SourceClass.uniformOfFintype_mem_translationInvariant (Randomness G F)))

@[simp]
theorem scheme_access (F : PosFormula n) (G : Type u) [AddCommGroup G] :
    (scheme F G).access = F.accessStructure :=
  rfl

@[simp]
theorem uniformScheme_access (F : PosFormula n) (G : Type u) [AddCommGroup G] [Fintype G] :
    (uniformScheme F G).access = F.accessStructure :=
  rfl

end Core

end BenalohLeichter

end Cslib.Crypto.Protocols.SecretSharing
