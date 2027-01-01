/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing -- shake: keep
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Analysis.MeanInequalities -- shake: keep
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locally decode/reject codes and algebraic Reed–Muller transformations

Formalizes Moshkovitz and Raz (2010; ECCC TR08-071, Secs. 6–8, 12–14): the core LDRC interface
(`MessageDomain`, `RMParams`, `reedMullerDomain`, `BipartiteConstraintGraph`, `GenericLDRC`,
`HasCompleteEncoding`, `HasListDecoding`, `HasListDecoding.of_leftAssignment` / Prop. 6.11), the
four Reed–Muller reader types (`RMLeftReader`, `RMLeftPointReader`, `TreeConstraint`,
`RMRightReader`, `RMRightPointReader`), and the three algebraic Reed–Muller transformations:

* **Power reduction (Sec. 12 / Lemma 8.4)**: `powerEmbed`, `powerReducePoly`, `powerPullbackPoly`,
  and completeness/soundness preservation on `RMLeftReader` and `RMLeftPointReader`.
* **Right degree reduction (Sec. 13 / Lemma 8.5)**: `GenericLDRC.rightDegreeReduce`,
  `rightDegreeReduceIncEquiv`, `expander_lightMatches_le`, `badEdge_lightRight_le`,
  `hasListDecoding_rightDegreeReduce`, and lifts on all four reader types.
* **Sunflowers / switching sides (Sec. 14 / Lemma 8.6)**: `RMLeftReader.toSunflowers` and
  `RMLeftPointReader.toSunflowers` (Props. 14.1/14.3, Lemmas 14.2/14.4).

## References

* D. Moshkovitz and R. Raz, *Two-query PCP with subconstant error*, J. ACM 57(5), 2010
  (ECCC TR08-071, 2008), Secs. 6–8 and 12–14.
* [Reed][Reed1954]; [Muller][Muller1954];
  [Reingold–Vadhan–Wigderson][ReingoldVadhanWigderson2002];
  [Hoory–Linial–Wigderson][HooryLinialWigderson2006]; [Arora–Barak][AroraBarak09].

## Attribution

Reuses read-only modules from `CslibFrontier` authored by Samuel Schlesinger
(`CslibFrontier/Foundations/Data/Code/ReedMuller.lean`,
`CslibFrontier/Tactic/TotalDegree.lean`) and Bolton Bailey and Samuel Schlesinger
(`CslibFrontier/Foundations/Combinatorics/Expander/Basic.lean`,
`CslibFrontier/Foundations/Combinatorics/Expander/Mixing.lean`).
-/

public section

namespace Cslib.PCP.Subconstant

open Cslib.Code Cslib.RotationMap Finset MvPolynomial
open scoped BigOperators

/-! ### Core LDRC interface (TR08-071 Sections 6–7) -/

/-- A message domain `⟨D, R, enc, dec⟩` (TR08-071 Def. 6.1) with `enc ⊆ dec`. -/
structure MessageDomain (D R : Type*) where
  /-- Messages accepted by the encoder (`D_enc`). -/
  enc : Set (D → R)
  /-- Messages returned by the list decoder (`D_dec`). -/
  dec : Set (D → R)
  /-- Every encodable message is decodable. -/
  enc_subset_dec : enc ⊆ dec

/-- Dimension and encoding/decoding degrees `(dim, encDeg, decDeg)` of a Reed–Muller domain. -/
structure RMParams where
  /-- Number of variables. -/
  dim : ℕ
  /-- Encoding degree bound. -/
  encDeg : ℕ
  /-- Decoding degree bound. -/
  decDeg : ℕ
  /-- Encoding degree does not exceed decoding degree. -/
  deg_le : encDeg ≤ decDeg

/-- Evaluation tables of `m`-variate polynomials over `F` of total degree at most `d`. -/
abbrev RMCodeword (F : Type*) [Field F] (m d : ℕ) : Type _ :=
  {f : (Fin m → F) → F // f ∈ reedMuller F m d}

/-- The Reed–Muller message domain for parameters `p : RMParams`. -/
noncomputable def reedMullerDomain (F : Type*) [Field F] (p : RMParams) :
    MessageDomain (Fin p.dim → F) F where
  enc := (reedMuller F p.dim p.encDeg : Set ((Fin p.dim → F) → F))
  dec := (reedMuller F p.dim p.decDeg : Set ((Fin p.dim → F) → F))
  enc_subset_dec _ hf :=
    let ⟨P, hP, hPe⟩ := mem_reedMuller.mp hf; mem_reedMuller.mpr ⟨P, hP.trans p.deg_le, hPe⟩

/-- Membership in `(reedMullerDomain F p).enc`. -/
@[simp, scoped grind =]
theorem mem_reedMullerDomain_enc {F : Type*} [Field F] {p : RMParams} {f : (Fin p.dim → F) → F} :
    f ∈ (reedMullerDomain F p).enc ↔ f ∈ reedMuller F p.dim p.encDeg := by rfl

/-- Membership in `(reedMullerDomain F p).dec`. -/
@[simp, scoped grind =]
theorem mem_reedMullerDomain_dec {F : Type*} [Field F] {p : RMParams} {f : (Fin p.dim → F) → F} :
    f ∈ (reedMullerDomain F p).dec ↔ f ∈ reedMuller F p.dim p.decDeg := by rfl

/-- A bipartite constraint graph `⟨(A, B, E), Ω, LA, LB, sat, label, proj⟩` (TR08-071 Def. 6.3). -/
structure BipartiteConstraintGraph (A B E Ω LA LB : Type*) where
  /-- Left endpoint of an edge. -/
  src : E → A
  /-- Right endpoint of an edge. -/
  dst : E → B
  /-- Local satisfiability constraint on a left vertex and its label. -/
  sat : A → LA → Prop
  /-- Label carried by an edge. -/
  label : E → Ω
  /-- Projection of a left-vertex label along an edge label to a right-vertex symbol. -/
  proj : A → LA → Ω → LB

namespace BipartiteConstraintGraph

variable {A B E Ω LA LB : Type*}

/-- Edge `e` is satisfied under `(CA, CB)` iff `sat` holds at `src e` and projection matches. -/
def SatisfiesEdge (G : BipartiteConstraintGraph A B E Ω LA LB) (CA : A → LA) (CB : B → LB)
    (e : E) : Prop :=
  G.sat (G.src e) (CA (G.src e)) ∧ G.proj (G.src e) (CA (G.src e)) (G.label e) = CB (G.dst e)

/-- Defining equation for `BipartiteConstraintGraph.SatisfiesEdge`. -/
@[scoped grind =]
theorem satisfiesEdge_iff (G : BipartiteConstraintGraph A B E Ω LA LB) (CA : A → LA) (CB : B → LB)
    (e : E) :
    G.SatisfiesEdge CA CB e ↔
      G.sat (G.src e) (CA (G.src e)) ∧
        G.proj (G.src e) (CA (G.src e)) (G.label e) = CB (G.dst e) := by rfl

/-- `G` is `dL`-left-regular if every left vertex has `dL` incident edges. -/
def IsLeftRegular (G : BipartiteConstraintGraph A B E Ω LA LB) [Fintype E] [DecidableEq A]
    (dL : ℕ) : Prop := ∀ a : A, #{e : E | G.src e = a} = dL

/-- Defining equation for `BipartiteConstraintGraph.IsLeftRegular`. -/
@[scoped grind =]
theorem isLeftRegular_iff (G : BipartiteConstraintGraph A B E Ω LA LB) [Fintype E] [DecidableEq A]
    (dL : ℕ) : G.IsLeftRegular dL ↔ ∀ a : A, #{e : E | G.src e = a} = dL := by rfl

/-- `G` is `dR`-right-regular if every right vertex has `dR` incident edges. -/
def IsRightRegular (G : BipartiteConstraintGraph A B E Ω LA LB) [Fintype E] [DecidableEq B]
    (dR : ℕ) : Prop := ∀ b : B, #{e : E | G.dst e = b} = dR

/-- Defining equation for `BipartiteConstraintGraph.IsRightRegular`. -/
@[scoped grind =]
theorem isRightRegular_iff (G : BipartiteConstraintGraph A B E Ω LA LB) [Fintype E] [DecidableEq B]
    (dR : ℕ) : G.IsRightRegular dR ↔ ∀ b : B, #{e : E | G.dst e = b} = dR := by rfl

end BipartiteConstraintGraph

/-- A generic bipartite locally decode/reject code (TR08-071 Defs. 6.9–6.10). -/
structure GenericLDRC (D R A B E Ω LA LB : Type*) where
  /-- Underlying message domain `⟨D, R, enc, dec⟩`. -/
  domain : MessageDomain D R
  /-- Underlying bipartite constraint graph. -/
  graph : BipartiteConstraintGraph A B E Ω LA LB
  /-- Encoding alphabet on the left side. -/
  encA : Set LA
  /-- Encoding alphabet on the right side. -/
  encB : Set LB
  /-- Edge-reading relation: edge `e` reads `f ∈ D_dec` under endpoint labels `σa, σb`. -/
  read : E → LA → LB → (D → R) → Prop

namespace GenericLDRC

variable {D R A B E Ω LA LB : Type*}

/-- **Completeness** (TR08-071 Def. 6.10(1)): every `f ∈ domain.enc` admits encoding assignments
satisfying every edge and reading `f`. -/
def HasCompleteEncoding (L : GenericLDRC D R A B E Ω LA LB) : Prop :=
  ∀ f ∈ L.domain.enc, ∃ (CA : A → LA) (CB : B → LB),
    (∀ a, CA a ∈ L.encA) ∧ (∀ b, CB b ∈ L.encB) ∧
      ∀ e : E, L.graph.SatisfiesEdge CA CB e ∧
        L.read e (CA (L.graph.src e)) (CB (L.graph.dst e)) f

/-- Defining equation for `GenericLDRC.HasCompleteEncoding`. -/
@[scoped grind =]
theorem hasCompleteEncoding_iff (L : GenericLDRC D R A B E Ω LA LB) :
    L.HasCompleteEncoding ↔ ∀ f ∈ L.domain.enc, ∃ (CA : A → LA) (CB : B → LB),
      (∀ a, CA a ∈ L.encA) ∧ (∀ b, CB b ∈ L.encB) ∧
        ∀ e : E, L.graph.SatisfiesEdge CA CB e ∧
          L.read e (CA (L.graph.src e)) (CB (L.graph.dst e)) f := by rfl

/-- Edges satisfied under `(CA, CB)` that fail to read any message in `list`. -/
noncomputable def badEdges (L : GenericLDRC D R A B E Ω LA LB) [Fintype E]
    (CA : A → LA) (CB : B → LB) (list : Finset (D → R)) : Finset E :=
  open Classical in
  univ.filter fun e => L.graph.SatisfiesEdge CA CB e ∧
    ∀ f ∈ list, ¬ L.read e (CA (L.graph.src e)) (CB (L.graph.dst e)) f

/-- Membership in `GenericLDRC.badEdges`. -/
@[simp, scoped grind =]
theorem mem_badEdges (L : GenericLDRC D R A B E Ω LA LB) [Fintype E]
    (CA : A → LA) (CB : B → LB) (list : Finset (D → R)) (e : E) :
    e ∈ L.badEdges CA CB list ↔ L.graph.SatisfiesEdge CA CB e ∧
      ∀ f ∈ list, ¬ L.read e (CA (L.graph.src e)) (CB (L.graph.dst e)) f := by
  classical simp [badEdges]

/-- Fraction of edges satisfied under `(CA, CB)` that fail to read any message in `list`. -/
noncomputable def badEdgeFrac (L : GenericLDRC D R A B E Ω LA LB) [Fintype E]
    (CA : A → LA) (CB : B → LB) (list : Finset (D → R)) : ℝ :=
  (#(L.badEdges CA CB list) : ℝ) / Fintype.card E

/-- Defining equation for `GenericLDRC.badEdgeFrac`. -/
@[scoped grind =]
theorem badEdgeFrac_def (L : GenericLDRC D R A B E Ω LA LB) [Fintype E]
    (CA : A → LA) (CB : B → LB) (list : Finset (D → R)) :
    L.badEdgeFrac CA CB list = (#(L.badEdges CA CB list) : ℝ) / Fintype.card E := by rfl

/-- **List decoding** (TR08-071 Def. 6.10(2)) with explicit error multiplier `errMul`. -/
def HasListDecoding (L : GenericLDRC D R A B E Ω LA LB) [Fintype E]
    (δmin errMul : ℝ) (lmax : ℝ → ℕ) : Prop :=
  ∀ (CB : B → LB) {δ : ℝ}, δmin ≤ δ → δ < 1 →
    ∃ list : Finset (D → R), (∀ f ∈ list, f ∈ L.domain.dec) ∧ list.card ≤ lmax δ ∧
      ∀ CA : A → LA, L.badEdgeFrac CA CB list ≤ errMul * δ

/-- Defining equation for `GenericLDRC.HasListDecoding`. -/
@[scoped grind =]
theorem hasListDecoding_iff (L : GenericLDRC D R A B E Ω LA LB) [Fintype E]
    (δmin errMul : ℝ) (lmax : ℝ → ℕ) :
    L.HasListDecoding δmin errMul lmax ↔
      ∀ (CB : B → LB) {δ : ℝ}, δmin ≤ δ → δ < 1 →
        ∃ list : Finset (D → R), (∀ f ∈ list, f ∈ L.domain.dec) ∧ list.card ≤ lmax δ ∧
          ∀ CA : A → LA, L.badEdgeFrac CA CB list ≤ errMul * δ := by rfl

/-- List decoding transfers whenever left assignments pull back without increasing `badEdges`. -/
theorem HasListDecoding.of_leftPullback [Fintype E] {A' Ω' LA' : Type*}
    {L : GenericLDRC D R A B E Ω LA LB} {L' : GenericLDRC D R A' B E Ω' LA' LB}
    {δmin errMul : ℝ} {lmax : ℝ → ℕ} (hL : L.HasListDecoding δmin errMul lmax)
    (hdom : L'.domain.dec = L.domain.dec)
    (hpull : ∀ (CB : B → LB) (list : Finset (D → R)) (CA' : A' → LA'),
      ∃ CA : A → LA, L'.badEdges CA' CB list ⊆ L.badEdges CA CB list) :
    L'.HasListDecoding δmin errMul lmax := by
  intro CB δ hδmin hδ1
  obtain ⟨list, hdec, hcard, herr⟩ := hL CB hδmin hδ1
  refine ⟨list, fun f hf => hdom ▸ hdec f hf, hcard, fun CA' => ?_⟩
  obtain ⟨CA, hsub⟩ := hpull CB list CA'
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
    (Nat.cast_nonneg _)).trans (herr CA)

/-- Symbols receiving at least a `δ` fraction of votes from `S` under `vote`. -/
noncomputable def heavyVotes {ι α : Type*} [DecidableEq α] (S : Finset ι) (vote : ι → α)
    (δ : ℝ) : Finset α :=
  open Classical in (S.image vote).filter fun σ => δ * #S ≤ #{x ∈ S | vote x = σ}

/-- Membership in `heavyVotes`. -/
theorem mem_heavyVotes {ι α : Type*} [DecidableEq α] (S : Finset ι) (vote : ι → α) (δ : ℝ)
    (σ : α) :
    σ ∈ heavyVotes S vote δ ↔ (∃ x ∈ S, vote x = σ) ∧ δ * #S ≤ #{x ∈ S | vote x = σ} := by
  classical simp [heavyVotes]

/-- At most `⌊1 / δ⌋₊` symbols can lie in `heavyVotes S vote δ`. -/
theorem card_heavyVotes_le {ι α : Type*} [DecidableEq α] (S : Finset ι) (vote : ι → α) {δ : ℝ}
    (hδ : 0 < δ) : #(heavyVotes S vote δ) ≤ ⌊1 / δ⌋₊ := by
  classical
  rcases Nat.eq_zero_or_pos #S with hS0 | hSpos
  · simp [heavyVotes, card_eq_zero.mp hS0]
  · have hsum : ∑ σ ∈ heavyVotes S vote δ, #{x ∈ S | vote x = σ} ≤ #S := by
      rw [← card_biUnion (fun σ₁ _ σ₂ _ hne =>
        disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
      exact card_le_card fun x hx => (mem_filter.mp (mem_biUnion.mp hx).choose_spec.2).1
    have hlow : (#(heavyVotes S vote δ) : ℝ) * (δ * #S) ≤
        ∑ σ ∈ heavyVotes S vote δ, (#{x ∈ S | vote x = σ} : ℝ) :=
      (by simp : _ = ∑ _ ∈ heavyVotes S vote δ, (δ * #S)).trans_le
        (sum_le_sum fun σ hσ => ((mem_heavyVotes S vote δ σ).mp hσ).2)
    have hsumR : ∑ σ ∈ heavyVotes S vote δ, (#{x ∈ S | vote x = σ} : ℝ) ≤ #S := by
      exact_mod_cast hsum
    have hSposR : (0 : ℝ) < #S := Nat.cast_pos.mpr hSpos
    exact Nat.le_floor ((le_div_iff₀ hδ).mpr (by nlinarith))

/-- Edges projecting into a heavy label `σ ∈ heavy (dst e)` that fail to read `list`. -/
noncomputable def heavyBadEdges (L : GenericLDRC D R A B E Ω LA LB) [Fintype E]
    (heavy : B → Finset LB) (CA : A → LA) (list : Finset (D → R)) : Finset E :=
  open Classical in
  univ.filter fun e => ∃ σ ∈ heavy (L.graph.dst e),
    L.graph.sat (L.graph.src e) (CA (L.graph.src e)) ∧
    L.graph.proj (L.graph.src e) (CA (L.graph.src e)) (L.graph.label e) = σ ∧
    ∀ f ∈ list, ¬ L.read e (CA (L.graph.src e)) σ f

/-- Membership in `heavyBadEdges`. -/
@[simp, scoped grind =]
theorem mem_heavyBadEdges (L : GenericLDRC D R A B E Ω LA LB) [Fintype E]
    (heavy : B → Finset LB) (CA : A → LA) (list : Finset (D → R)) (e : E) :
    e ∈ L.heavyBadEdges heavy CA list ↔ ∃ σ ∈ heavy (L.graph.dst e),
      L.graph.sat (L.graph.src e) (CA (L.graph.src e)) ∧
      L.graph.proj (L.graph.src e) (CA (L.graph.src e)) (L.graph.label e) = σ ∧
      ∀ f ∈ list, ¬ L.read e (CA (L.graph.src e)) σ f := by
  classical simp [heavyBadEdges]

/-- **Union list decoding over per-vertex heavy label sets** (TR08-071 Prop. 6.11 & Lemma 13.3). -/
theorem exists_list_of_heavyLabels [Fintype E] [Nonempty E]
    {L : GenericLDRC D R A B E Ω LA LB} {δmin errMul : ℝ} {lmax : ℝ → ℕ}
    (hL : L.HasListDecoding δmin errMul lmax) (hMul : 0 ≤ errMul)
    (heavy : B → Finset LB) {δ : ℝ} (hδ0 : 0 < δ) (hδmin : δmin ≤ δ ^ 2) (hδ1 : δ < 1)
    (hcard : ∀ b : B, #(heavy b) ≤ ⌊1 / δ⌋₊) :
    ∃ list : Finset (D → R), (∀ f ∈ list, f ∈ L.domain.dec) ∧
      list.card ≤ ⌊1 / δ⌋₊ * lmax (δ ^ 2) ∧
      ∀ CA : A → LA, (#(L.heavyBadEdges heavy CA list) : ℝ) ≤ errMul * δ * Fintype.card E := by
  classical
  rcases isEmpty_or_nonempty LB with hEmpty | ⟨⟨σ₀⟩⟩
  · refine ⟨∅, by simp, by simp, fun CA => ?_⟩
    have h0 : L.heavyBadEdges heavy CA ∅ = ∅ := by
      ext e; simp only [L.mem_heavyBadEdges, notMem_empty, iff_false, not_exists]
      exact fun σ => hEmpty.elim σ
    rw [h0, card_empty, Nat.cast_zero]; positivity
  set s := ⌊1 / δ⌋₊
  let CBj (j : Fin s) (b : B) : LB := (heavy b).toList.getD j.val σ₀
  choose listj hlistj_dec hlistj_card hlistj_err using fun j => hL (CBj j) hδmin (by nlinarith)
  let Lall : Finset (D → R) := univ.biUnion listj
  refine ⟨Lall, fun f hf => let ⟨j, _, hfj⟩ := mem_biUnion.mp hf; hlistj_dec j f hfj,
    card_biUnion_le.trans ((sum_le_sum fun j _ => hlistj_card j).trans (by simp)), fun CA => ?_⟩
  have hEposR : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : L.heavyBadEdges heavy CA Lall ⊆
      univ.biUnion fun j => L.badEdges CA (CBj j) (listj j) := by
    intro e he
    obtain ⟨σ, hσ, hsat, hproj, hno⟩ := (L.mem_heavyBadEdges heavy CA Lall e).mp he
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (mem_toList.mpr hσ)
    have hks : k < s := hk.trans_le (by simpa using hcard (L.graph.dst e))
    have heq : CBj ⟨k, hks⟩ (L.graph.dst e) = σ := by
      dsimp only [CBj]; rw [List.getD_eq_getElem _ _ hk, hget]
    exact mem_biUnion.mpr ⟨⟨k, hks⟩, mem_univ _, (L.mem_badEdges ..).mpr ⟨⟨hsat,
      hproj.trans heq.symm⟩, fun f hf => heq ▸ hno f (mem_biUnion.mpr ⟨⟨k, hks⟩, mem_univ _, hf⟩)⟩⟩
  have hcnt : (#(L.heavyBadEdges heavy CA Lall) : ℝ) ≤
      ∑ j : Fin s, (#(L.badEdges CA (CBj j) (listj j)) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  calc (#(L.heavyBadEdges heavy CA Lall) : ℝ)
      ≤ ∑ j : Fin s, (#(L.badEdges CA (CBj j) (listj j)) : ℝ) := hcnt
    _ ≤ (s : ℝ) * (errMul * δ ^ 2 * Fintype.card E) :=
        (sum_le_sum fun j _ => (div_le_iff₀ hEposR).mp (hlistj_err j CA)).trans (by simp)
    _ ≤ (1 / δ) * (errMul * δ ^ 2 * Fintype.card E) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = errMul * δ * Fintype.card E := by field_simp [hδ0.ne']

/-- **List decoding from a left-side assignment** (TR08-071 Prop. 6.11). -/
theorem HasListDecoding.of_leftAssignment [Fintype E] [Nonempty E]
    {L : GenericLDRC D R A B E Ω LA LB} {δmin errMul : ℝ} {lmax : ℝ → ℕ}
    (hL : L.HasListDecoding δmin errMul lmax)
    (CA : A → LA) {δ : ℝ} (hδ0 : 0 < δ) (hδmin : δmin ≤ δ ^ 2) (hδ1 : δ < 1) :
    ∃ list : Finset (D → R), (∀ f ∈ list, f ∈ L.domain.dec) ∧
      list.card ≤ ⌊1 / δ⌋₊ * lmax (δ ^ 2) ∧
      ∀ CB : B → LB, L.badEdgeFrac CA CB list ≤ (errMul + 1) * δ := by
  classical
  rcases isEmpty_or_nonempty LB with hEmpty | ⟨⟨σ₀⟩⟩
  · exact ⟨∅, by simp, by simp, fun CB =>
      (hEmpty.false (CB (L.graph.dst (Classical.arbitrary E)))).elim⟩
  obtain ⟨list₀, _, _, herr₀⟩ := hL (fun _ => σ₀) hδmin (by nlinarith)
  have hMul : 0 ≤ errMul := nonneg_of_mul_nonneg_left
    ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (herr₀ CA)) (sq_pos_of_pos hδ0)
  let inE (b : B) : Finset E := univ.filter fun e => L.graph.dst e = b
  let vote (e : E) : LB := L.graph.proj (L.graph.src e) (CA (L.graph.src e)) (L.graph.label e)
  let heavy (b : B) : Finset LB := heavyVotes (inE b) vote δ
  obtain ⟨list, hdec, hcard, hheavyErr⟩ := exists_list_of_heavyLabels hL hMul heavy hδ0 hδmin hδ1
    (fun b => card_heavyVotes_le (inE b) vote hδ0)
  refine ⟨list, hdec, hcard, fun CB => ?_⟩
  let bad1 : Finset E := univ.filter fun e =>
    L.graph.SatisfiesEdge CA CB e ∧ CB (L.graph.dst e) ∉ heavy (L.graph.dst e)
  have hbad1 : (#bad1 : ℝ) ≤ δ * Fintype.card E := by
    have hfib (b : B) : (#{e ∈ bad1 | L.graph.dst e = b} : ℝ) ≤ δ * #(inE b) := by
      rcases Nat.eq_zero_or_pos #{e ∈ bad1 | L.graph.dst e = b} with h0 | hpos
      · simp only [h0, Nat.cast_zero]; positivity
      · obtain ⟨e₀, he₀⟩ := card_pos.mp hpos; obtain ⟨hb₀, hd₀⟩ := mem_filter.mp he₀
        obtain ⟨hsat₀, hnh₀⟩ := (mem_filter.mp hb₀).2
        have hlt : (#{e ∈ inE b | vote e = CB b} : ℝ) < δ * #(inE b) :=
          lt_of_not_ge fun h => (hd₀ ▸ hnh₀) ((mem_heavyVotes ..).mpr
            ⟨⟨e₀, mem_filter.mpr ⟨mem_univ _, hd₀⟩, by simpa [vote, hd₀] using hsat₀.2⟩, h⟩)
        exact le_trans (mod_cast card_le_card fun e he => by
          obtain ⟨hb, hd⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd⟩,
            by simpa [vote, hd] using (mem_filter.mp hb).2.1.2⟩) hlt.le
    let imgB : Finset B := univ.image L.graph.dst
    have hsumE : ∑ b ∈ imgB, (#(inE b) : ℝ) = Fintype.card E := by
      simpa [inE] using congrArg (Nat.cast (R := ℝ)) (card_eq_sum_card_fiberwise (f := L.graph.dst)
        (t := imgB) (s := univ) (fun e _ => mem_image.mpr ⟨e, mem_univ _, rfl⟩)).symm
    rw [card_eq_sum_card_fiberwise (f := L.graph.dst) (t := imgB)
      (fun e _ => mem_image.mpr ⟨e, mem_univ _, rfl⟩), Nat.cast_sum]
    exact (sum_le_sum fun b _ => hfib b).trans (by rw [← mul_sum, hsumE])
  have hcnt : (#(L.badEdges CA CB list) : ℝ) ≤
      (#bad1 : ℝ) + (#(L.heavyBadEdges heavy CA list) : ℝ) := by
    refine mod_cast (card_le_card fun e he => ?_).trans (card_union_le _ _)
    obtain ⟨hsat, hno⟩ := (L.mem_badEdges ..).mp he
    by_cases hm : CB (L.graph.dst e) ∈ heavy (L.graph.dst e)
    · exact mem_union_right _ ((L.mem_heavyBadEdges ..).mpr ⟨_, hm, hsat.1, hsat.2, hno⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hsat, hm⟩)
  rw [badEdgeFrac, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  linarith [hheavyErr CA]

/-- Side-swapped list decoding from a projection pulling back left assignments of `L'` to right
assignments of `L`. -/
theorem HasListDecoding.of_sideSwap [Fintype E] [Nonempty E] {A' Ω' LA' : Type*}
    {L : GenericLDRC D R A B E Ω LA LB} {L' : GenericLDRC D R A' A E Ω' LA' LA}
    {δmin errMul : ℝ} {lmax : ℝ → ℕ} (hL : L.HasListDecoding δmin errMul lmax)
    (hδmin : 0 < δmin) (hdom : L'.domain.dec = L.domain.dec)
    (hproj : ∀ (CA' : A' → LA'), ∃ CB : B → LB,
      ∀ (CB' : A → LA) (list : Finset (D → R)),
        L'.badEdges CA' CB' list ⊆ L.badEdges CB' CB list) :
    L'.HasListDecoding (Real.sqrt δmin) (errMul + 1) (fun δ => ⌊1 / δ⌋₊ * lmax (δ ^ 2)) := by
  intro CB' δ hδmin' hδ1
  have hδ0 : 0 < δ := lt_of_lt_of_le (Real.sqrt_pos.mpr hδmin) hδmin'
  have hδsq : δmin ≤ δ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg δmin) hδmin'
    rwa [Real.mul_self_sqrt hδmin.le, ← sq] at this
  obtain ⟨list, hdec, hcard, herr⟩ := hL.of_leftAssignment CB' hδ0 hδsq hδ1
  refine ⟨list, fun f hf => hdom ▸ hdec f hf, hcard, fun CA' => ?_⟩
  obtain ⟨CB, hsub⟩ := hproj CA'
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hsub CB' list)))
    (Nat.cast_nonneg _)).trans (herr CB)

end GenericLDRC

/-! ### Reed–Muller reader interfaces (TR08-071 Section 7) -/

/-- A **Reed–Muller Left Reader** (`RM-LR`, TR08-071 Def. 7.1) reducing `p` to `q` on `k`-tuples. -/
structure RMLeftReader (F : Type*) [Field F] (p q : RMParams) (k : ℕ) (A B E : Type*) where
  /-- Left endpoint of an edge. -/
  src : E → A
  /-- Right endpoint of an edge. -/
  dst : E → B
  /-- Evaluation point in `F ^ q.dim` carried by an edge. -/
  label : E → (Fin q.dim → F)
  /-- `k`-tuple of points in `F ^ p.dim` evaluated by each left vertex. -/
  tup : A → Fin k → (Fin p.dim → F)
  /-- Fixed evaluation points `p₁, …, pₖ ∈ F ^ q.dim`. -/
  evalPts : Fin k → (Fin q.dim → F)

section Readers

variable {F : Type*} [Field F] {p q : RMParams} {k depth : ℕ} {A B E Ω : Type*}

/-- View an `RMLeftReader` as a `GenericLDRC`. -/
@[expose] noncomputable def RMLeftReader.toGenericLDRC (G : RMLeftReader F p q k A B E) :
    GenericLDRC (Fin p.dim → F) F A B E (Fin q.dim → F) (RMCodeword F q.dim q.decDeg) F :=
  { domain := reedMullerDomain F p
    graph := ⟨G.src, G.dst, fun _ _ => True, G.label, fun _ σa pt => σa.val pt⟩
    encA := {σa | σa.val ∈ reedMuller F q.dim q.encDeg}, encB := Set.univ
    read := fun e σa _ f => ∀ i : Fin k, σa.val (G.evalPts i) = f (G.tup (G.src e) i) }

/-- Edge satisfaction of `RMLeftReader.toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMLeftReader.satisfiesEdge_toGenericLDRC (G : RMLeftReader F p q k A B E)
    (CA : A → RMCodeword F q.dim q.decDeg) (CB : B → F) (e : E) :
    G.toGenericLDRC.graph.SatisfiesEdge CA CB e ↔
      (CA (G.src e)).val (G.label e) = CB (G.dst e) := by
  simp [BipartiteConstraintGraph.satisfiesEdge_iff, toGenericLDRC]

/-- Edge reading of `RMLeftReader.toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMLeftReader.read_toGenericLDRC (G : RMLeftReader F p q k A B E) (e : E)
    (σa : RMCodeword F q.dim q.decDeg) (σb : F) (f : (Fin p.dim → F) → F) :
    G.toGenericLDRC.read e σa σb f ↔
      ∀ i : Fin k, σa.val (G.evalPts i) = f (G.tup (G.src e) i) := by rfl

/-- A **Reed–Muller Left+Point Reader** (`RM-LPR`, TR08-071 Def. 7.2). -/
structure RMLeftPointReader (F : Type*) [Field F] (p q : RMParams) (k : ℕ) (A B E : Type*) where
  /-- Underlying Reed–Muller left reader. -/
  base : RMLeftReader F p q k A B E
  /-- Point in `F ^ p.dim` associated to each right vertex. -/
  pnt : B → (Fin p.dim → F)

/-- View an `RMLeftPointReader` as a `GenericLDRC`. -/
@[expose] noncomputable def RMLeftPointReader.toGenericLDRC (G : RMLeftPointReader F p q k A B E) :
    GenericLDRC (Fin p.dim → F) F A B E (Fin q.dim → F) (RMCodeword F q.dim q.decDeg) F :=
  { G.base.toGenericLDRC with
    read := fun e σa σb f => G.base.toGenericLDRC.read e σa σb f ∧ σb = f (G.pnt (G.base.dst e)) }

/-- Edge reading of `RMLeftPointReader.toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMLeftPointReader.read_toGenericLDRC (G : RMLeftPointReader F p q k A B E) (e : E)
    (σa : RMCodeword F q.dim q.decDeg) (σb : F) (f : (Fin p.dim → F) → F) :
    G.toGenericLDRC.read e σa σb f ↔
      (∀ i : Fin k, σa.val (G.base.evalPts i) = f (G.base.tup (G.base.src e) i)) ∧
        σb = f (G.pnt (G.base.dst e)) := by rfl

/-- Rooted tree satisfiability constraints of uniform `depth` on leaves `Ω` over `F ^ w`. -/
structure TreeConstraint (F : Type*) [Field F] (w depth : ℕ) (Ω : Type*) where
  /-- Identifier of the ancestor node of leaf `ξ` at level `i`. -/
  ancestor : Fin depth → Ω → ℕ
  /-- Evaluation point in `F ^ w` that leaf `ξ` assigns to its level-`i` ancestor. -/
  point : Ω → Fin depth → (Fin w → F)

/-- Leaf assignment `σ` satisfies `T` when leaves sharing a level-`i` ancestor agree on it. -/
def TreeConstraint.Satisfied {w dw' : ℕ} (T : TreeConstraint F w depth Ω)
    (σ : Ω → RMCodeword F w dw') : Prop :=
  ∀ (i : Fin depth) (ξ₁ ξ₂ : Ω), T.ancestor i ξ₁ = T.ancestor i ξ₂ →
    (σ ξ₁).val (T.point ξ₁ i) = (σ ξ₂).val (T.point ξ₂ i)

/-- Defining equation for `TreeConstraint.Satisfied`. -/
@[scoped grind =]
theorem TreeConstraint.satisfied_iff {w dw' : ℕ} (T : TreeConstraint F w depth Ω)
    (σ : Ω → RMCodeword F w dw') :
    T.Satisfied σ ↔ ∀ (i : Fin depth) (ξ₁ ξ₂ : Ω), T.ancestor i ξ₁ = T.ancestor i ξ₂ →
      (σ ξ₁).val (T.point ξ₁ i) = (σ ξ₂).val (T.point ξ₂ i) := by rfl

/-- A **Reed–Muller Right Reader** (`RM-RR`, TR08-071 Def. 7.5). -/
structure RMRightReader (F : Type*) [Field F] (p q : RMParams) (k depth : ℕ)
    (A B E Ω : Type*) where
  /-- Left endpoint of an edge. -/
  src : E → A
  /-- Right endpoint of an edge. -/
  dst : E → B
  /-- Leaf index in `Ω` carried by an edge. -/
  label : E → Ω
  /-- Tree satisfiability constraint at each left vertex. -/
  tree : A → TreeConstraint F q.dim depth Ω
  /-- `k`-tuple of points in `F ^ p.dim` evaluated by each right vertex. -/
  tup : B → Fin k → (Fin p.dim → F)
  /-- Fixed evaluation points `p₁, …, pₖ ∈ F ^ q.dim`. -/
  evalPts : Fin k → (Fin q.dim → F)

/-- View an `RMRightReader` as a `GenericLDRC`. -/
@[expose] noncomputable def RMRightReader.toGenericLDRC (G : RMRightReader F p q k depth A B E Ω) :
    GenericLDRC (Fin p.dim → F) F A B E Ω (Ω → RMCodeword F q.dim q.decDeg)
      (RMCodeword F q.dim q.decDeg) :=
  { domain := reedMullerDomain F p
    graph := ⟨G.src, G.dst, fun a σa => (G.tree a).Satisfied σa, G.label, fun _ σa ξ => σa ξ⟩
    encA := {σa | ∀ ξ, (σa ξ).val ∈ reedMuller F q.dim q.encDeg}
    encB := {σb | σb.val ∈ reedMuller F q.dim q.encDeg}
    read := fun e _ σb f => ∀ i : Fin k, σb.val (G.evalPts i) = f (G.tup (G.dst e) i) }

/-- Edge satisfaction of `RMRightReader.toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMRightReader.satisfiesEdge_toGenericLDRC (G : RMRightReader F p q k depth A B E Ω)
    (CA : A → Ω → RMCodeword F q.dim q.decDeg) (CB : B → RMCodeword F q.dim q.decDeg) (e : E) :
    G.toGenericLDRC.graph.SatisfiesEdge CA CB e ↔
      (G.tree (G.src e)).Satisfied (CA (G.src e)) ∧ CA (G.src e) (G.label e) = CB (G.dst e) := by
  simp [BipartiteConstraintGraph.satisfiesEdge_iff, toGenericLDRC]

/-- Edge reading of `RMRightReader.toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMRightReader.read_toGenericLDRC (G : RMRightReader F p q k depth A B E Ω) (e : E)
    (σa : Ω → RMCodeword F q.dim q.decDeg) (σb : RMCodeword F q.dim q.decDeg)
    (f : (Fin p.dim → F) → F) :
    G.toGenericLDRC.read e σa σb f ↔
      ∀ i : Fin k, σb.val (G.evalPts i) = f (G.tup (G.dst e) i) := by rfl

/-- A **Reed–Muller Right+Point Reader** (`RM-RPR`, TR08-071 Def. 7.6) of tree depth `depth + 1`. -/
structure RMRightPointReader (F : Type*) [Field F] (p q : RMParams) (k depth : ℕ)
    (A B E Ω : Type*) where
  /-- Underlying Reed–Muller right reader of tree depth `depth + 1`. -/
  base : RMRightReader F p q k (depth + 1) A B E Ω
  /-- Distinguished leaf used to read the shared root evaluation. -/
  rootLeaf : Ω
  /-- Point in `F ^ p.dim` associated to each left vertex. -/
  pnt : A → (Fin p.dim → F)
  /-- All leaves share the same root ancestor at depth `0`. -/
  root_shared : ∀ (a : A) (ξ : Ω), (base.tree a).ancestor 0 ξ = (base.tree a).ancestor 0 rootLeaf

/-- Point evaluation `evalp(a, σa)` at the shared root via `rootLeaf`. -/
def RMRightPointReader.evalp (G : RMRightPointReader F p q k depth A B E Ω) (a : A)
    (σa : Ω → RMCodeword F q.dim q.decDeg) : F :=
  (σa G.rootLeaf).val ((G.base.tree a).point G.rootLeaf 0)

/-- Defining equation for `RMRightPointReader.evalp`. -/
@[simp, scoped grind =]
theorem RMRightPointReader.evalp_def (G : RMRightPointReader F p q k depth A B E Ω) (a : A)
    (σa : Ω → RMCodeword F q.dim q.decDeg) :
    G.evalp a σa = (σa G.rootLeaf).val ((G.base.tree a).point G.rootLeaf 0) := by rfl

/-- View an `RMRightPointReader` as a `GenericLDRC`. -/
@[expose] noncomputable def RMRightPointReader.toGenericLDRC
    (G : RMRightPointReader F p q k depth A B E Ω) :
    GenericLDRC (Fin p.dim → F) F A B E Ω (Ω → RMCodeword F q.dim q.decDeg)
      (RMCodeword F q.dim q.decDeg) :=
  { G.base.toGenericLDRC with
    read := fun e σa σb f =>
      G.base.toGenericLDRC.read e σa σb f ∧ G.evalp (G.base.src e) σa = f (G.pnt (G.base.src e)) }

/-- Edge reading of `RMRightPointReader.toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMRightPointReader.read_toGenericLDRC (G : RMRightPointReader F p q k depth A B E Ω) (e : E)
    (σa : Ω → RMCodeword F q.dim q.decDeg) (σb : RMCodeword F q.dim q.decDeg)
    (f : (Fin p.dim → F) → F) :
    G.toGenericLDRC.read e σa σb f ↔
      (∀ i : Fin k, σb.val (G.base.evalPts i) = f (G.base.tup (G.base.dst e) i)) ∧
        G.evalp (G.base.src e) σa = f (G.pnt (G.base.src e)) := by rfl

end Readers

/-! ### Power reduction (TR08-071 Section 12 / Lemma 8.4) -/

section PowerReduction

variable {F : Type*} [Field F] {p q : RMParams} {dw₂' k : ℕ} {A B E : Type*}

/-- Number of binary-power coordinates per variable needed for degrees `≤ d₁`. -/
def powerBits (d₁ : ℕ) : ℕ := Nat.clog 2 (d₁ + 1)

/-- Defining equation for `powerBits`. -/
@[scoped grind =]
theorem powerBits_def (d₁ : ℕ) : powerBits d₁ = Nat.clog 2 (d₁ + 1) := by rfl

/-- `d₁ < 2 ^ powerBits d₁`. -/
theorem lt_two_pow_powerBits (d₁ : ℕ) : d₁ < 2 ^ powerBits d₁ :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (d₁ + 1))

/-- Every bit weight `2 ^ j` for `j < powerBits d₁` is at most `d₁`. -/
theorem two_pow_le_of_lt_powerBits {d₁ j : ℕ} (hj : j < powerBits d₁) : 2 ^ j ≤ d₁ :=
  Nat.lt_succ_iff.mp ((Nat.lt_clog_iff_pow_lt (by decide)).mp hj)

/-- Power-reduced Reed–Muller parameters `(q.dim * b, q.dim * b, dw₂')`. -/
abbrev RMParams.powerReduce (q : RMParams) (dw₂' : ℕ) (hdw₂ : q.dim * powerBits q.encDeg ≤ dw₂') :
    RMParams :=
  ⟨q.dim * powerBits q.encDeg, q.dim * powerBits q.encDeg, dw₂', hdw₂⟩

/-- Power-embedding map `F ^ w → F ^ (w * b)` sending `x` to `((xᵢ) ^ (2 ^ j))_{i, j}`. -/
def powerEmbed (w b : ℕ) (x : Fin w → F) : Fin (w * b) → F :=
  fun idx => (x (finProdFinEquiv.symm idx).1) ^ (2 ^ (finProdFinEquiv.symm idx).2.val)

/-- Defining equation for `powerEmbed`. -/
@[scoped grind =]
theorem powerEmbed_apply (w b : ℕ) (x : Fin w → F) (idx : Fin (w * b)) :
    powerEmbed w b x idx =
      (x (finProdFinEquiv.symm idx).1) ^ (2 ^ (finProdFinEquiv.symm idx).2.val) := by rfl

/-- `powerEmbed` evaluated at a paired coordinate `(i, j)`. -/
@[simp, scoped grind =]
theorem powerEmbed_finProdFinEquiv (w b : ℕ) (x : Fin w → F) (i : Fin w) (j : Fin b) :
    powerEmbed w b x (finProdFinEquiv (i, j)) = (x i) ^ (2 ^ j.val) := by simp [powerEmbed]

/-- Binary-bit exponent expansion of a monomial exponent vector `s : Fin w →₀ ℕ`. -/
noncomputable def bitFinsupp (w b : ℕ) (s : Fin w →₀ ℕ) : Fin (w * b) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun idx =>
    if (s (finProdFinEquiv.symm idx).1).testBit (finProdFinEquiv.symm idx).2.val then 1 else 0

/-- Defining equation for `bitFinsupp`. -/
@[simp, scoped grind =]
theorem bitFinsupp_apply (w b : ℕ) (s : Fin w →₀ ℕ) (idx : Fin (w * b)) :
    bitFinsupp w b s idx =
      if (s (finProdFinEquiv.symm idx).1).testBit (finProdFinEquiv.symm idx).2.val
      then 1 else 0 := by rfl

private theorem sum_testBit_two_pow {n b : ℕ} (hn : n < 2 ^ b) :
    ∑ j : Fin b, (if n.testBit j.val then 2 ^ j.val else 0) = n := by
  induction b generalizing n with
  | zero => simp at hn; simp [hn]
  | succ b ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_succ, pow_succ']
    have hlow : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    have hhi : ∑ j : Fin b, (if (n / 2).testBit j.val then 2 * 2 ^ j.val else 0) =
        2 * ∑ j : Fin b, (if (n / 2).testBit j.val then 2 ^ j.val else 0) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hlow, hhi, ih (by rw [pow_succ'] at hn; omega), Nat.mod_add_div]

/-- Multilinear binary-bit reduction of `P ∈ F[X₀, …, X_{w-1}]` to `F[Y_{0,0}, …, Y_{w-1,b-1}]`. -/
noncomputable def powerReducePoly (w b : ℕ) (P : MvPolynomial (Fin w) F) :
    MvPolynomial (Fin (w * b)) F :=
  ∑ s ∈ P.support, monomial (bitFinsupp w b s) (P.coeff s)

/-- Defining equation for `powerReducePoly`. -/
@[scoped grind =]
theorem powerReducePoly_def (w b : ℕ) (P : MvPolynomial (Fin w) F) :
    powerReducePoly w b P = ∑ s ∈ P.support, monomial (bitFinsupp w b s) (P.coeff s) := by rfl

/-- Every variable has individual degree at most `1` in `powerReducePoly w b P`. -/
theorem degreeOf_powerReducePoly_le_one (w b : ℕ) (P : MvPolynomial (Fin w) F)
    (idx : Fin (w * b)) : (powerReducePoly w b P).degreeOf idx ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨s, _, hms⟩ := mem_biUnion.mp (support_sum hm)
  rw [mem_singleton.mp (support_monomial_subset hms), bitFinsupp_apply]
  split_ifs <;> omega

/-- `powerReducePoly w b P` has total degree at most `w * b`. -/
theorem totalDegree_powerReducePoly_le (w b : ℕ) (P : MvPolynomial (Fin w) F) :
    (powerReducePoly w b P).totalDegree ≤ w * b := by
  total_degree [powerReducePoly]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact (sum_le_sum (g := fun _ => 1) fun idx _ => by
    simp only [id_eq, bitFinsupp_apply]; split_ifs <;> omega).trans (by simp)

/-- Exact evaluation preservation of `powerReducePoly` whenever `P.totalDegree < 2 ^ b`. -/
theorem eval_powerReducePoly (w b : ℕ) {P : MvPolynomial (Fin w) F}
    (hdeg : P.totalDegree < 2 ^ b) (x : Fin w → F) :
    eval (powerEmbed w b x) (powerReducePoly w b P) = eval x P := by
  rw [powerReducePoly, map_sum, eval_eq']
  refine sum_congr rfl fun s hs => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  rw [← Fintype.prod_equiv finProdFinEquiv
      (fun p => powerEmbed w b x (finProdFinEquiv p) ^ bitFinsupp w b s (finProdFinEquiv p))
      (fun idx => powerEmbed w b x idx ^ bitFinsupp w b s idx) (fun _ => rfl),
    Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  have hsi : s i < 2 ^ b := by
    have h1 : s i ≤ s.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (h1.trans (Finset.le_sup (f := fun t => t.sum fun _ e => e) hs)).trans_lt hdeg
  rw [show (∏ j : Fin b, powerEmbed w b x (finProdFinEquiv (i, j)) ^
        bitFinsupp w b s (finProdFinEquiv (i, j))) =
      ∏ j : Fin b, x i ^ (if (s i).testBit j.val then 2 ^ j.val else 0) from
      prod_congr rfl fun j _ => by
        simp only [powerEmbed_finProdFinEquiv, bitFinsupp_apply, Equiv.symm_apply_apply]
        split_ifs <;> simp,
    prod_pow_eq_pow_sum, sum_testBit_two_pow hsi]

/-- Algebraic pullback substituting `Xᵢ ^ (2 ^ j)` for each variable `Y_{i, j}`. -/
noncomputable def powerPullbackPoly (w b : ℕ) (Q : MvPolynomial (Fin (w * b)) F) :
    MvPolynomial (Fin w) F :=
  aeval (fun idx : Fin (w * b) =>
    (X (finProdFinEquiv.symm idx).1 : MvPolynomial (Fin w) F) ^
      (2 ^ (finProdFinEquiv.symm idx).2.val)) Q

/-- Defining equation for `powerPullbackPoly`. -/
@[scoped grind =]
theorem powerPullbackPoly_def (w b : ℕ) (Q : MvPolynomial (Fin (w * b)) F) :
    powerPullbackPoly w b Q = aeval (fun idx : Fin (w * b) =>
      (X (finProdFinEquiv.symm idx).1 : MvPolynomial (Fin w) F) ^
        (2 ^ (finProdFinEquiv.symm idx).2.val)) Q := by rfl

/-- `powerPullbackPoly` multiplies total degree by at most `d₁` when `b = powerBits d₁`. -/
theorem totalDegree_powerPullbackPoly_le (w d₁ : ℕ)
    (Q : MvPolynomial (Fin (w * powerBits d₁)) F) :
    (powerPullbackPoly w (powerBits d₁) Q).totalDegree ≤ Q.totalDegree * d₁ :=
  Cslib.Tactic.TotalDegree.totalDegree_aeval_le_mul (fun idx => by
    total_degree; exact two_pow_le_of_lt_powerBits (finProdFinEquiv.symm idx).2.isLt) Q

/-- Evaluating `powerPullbackPoly w b Q` at `x` equals evaluating `Q` at `powerEmbed w b x`. -/
@[simp, scoped grind =]
theorem eval_powerPullbackPoly (w b : ℕ) (Q : MvPolynomial (Fin (w * b)) F) (x : Fin w → F) :
    eval x (powerPullbackPoly w b Q) = eval (powerEmbed w b x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [powerPullbackPoly]
  | add p q hp hq => simp only [powerPullbackPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p idx hp =>
    simp only [powerPullbackPoly, map_mul, eval_X, aeval_X, map_pow] at hp ⊢; rw [hp, powerEmbed]

/-- Pull back a Reed–Muller codeword along `powerEmbed`. -/
def powerPullbackCodeword {w dw dw' dw₂' : ℕ} (hdeg : dw₂' * dw ≤ dw')
    (σ : RMCodeword F (w * powerBits dw) dw₂') : RMCodeword F w dw' :=
  ⟨fun x => σ.val (powerEmbed w (powerBits dw) x), by
    obtain ⟨Q, hQ, hQe⟩ := mem_reedMuller.mp σ.property
    refine mem_reedMuller.mpr ⟨powerPullbackPoly w (powerBits dw) Q,
      (totalDegree_powerPullbackPoly_le w dw Q).trans ((Nat.mul_le_mul_right dw hQ).trans hdeg),
      funext fun x => ?_⟩
    rw [eval_powerPullbackPoly, congrFun hQe]⟩

/-- Defining equation for `powerPullbackCodeword`. -/
@[simp, scoped grind =]
theorem powerPullbackCodeword_apply {w dw dw' dw₂' : ℕ} (hdeg : dw₂' * dw ≤ dw')
    (σ : RMCodeword F (w * powerBits dw) dw₂') (x : Fin w → F) :
    (powerPullbackCodeword hdeg σ).val x = σ.val (powerEmbed w (powerBits dw) x) := by rfl

/-- Lift an encoding Reed–Muller codeword to a multilinear codeword matching it on `powerEmbed`. -/
theorem exists_powerReduceCodeword {w dw dw₂' : ℕ} (hdw₂ : w * powerBits dw ≤ dw₂')
    {f : (Fin w → F) → F} (hf : f ∈ reedMuller F w dw) :
    ∃ σ : RMCodeword F (w * powerBits dw) dw₂',
      σ.val ∈ reedMuller F (w * powerBits dw) (w * powerBits dw) ∧
        ∀ x : Fin w → F, σ.val (powerEmbed w (powerBits dw) x) = f x := by
  obtain ⟨P, hP, rfl⟩ := mem_reedMuller.mp hf
  let Q := powerReducePoly w (powerBits dw) P
  have hQdeg := totalDegree_powerReducePoly_le w (powerBits dw) P
  exact ⟨⟨fun y => eval y Q, eval_mem_reedMuller (hQdeg.trans hdw₂)⟩, eval_mem_reedMuller hQdeg,
    fun x => eval_powerReducePoly w (powerBits dw) (hP.trans_lt (lt_two_pow_powerBits dw)) x⟩

/-- **Power reduction on `RMLeftReader`** (TR08-071 Section 12 / Lemma 8.4(1)). -/
@[expose] def RMLeftReader.powerReduce (G : RMLeftReader F p q k A B E)
    (hdw₂ : q.dim * powerBits q.encDeg ≤ dw₂') :
    RMLeftReader F p (q.powerReduce dw₂' hdw₂) k A B E :=
  { src := G.src, dst := G.dst, label := fun e => powerEmbed q.dim (powerBits q.encDeg) (G.label e)
    tup := G.tup, evalPts := fun i => powerEmbed q.dim (powerBits q.encDeg) (G.evalPts i) }

/-- Power reduction preserves completeness of `RMLeftReader`. -/
theorem RMLeftReader.hasCompleteEncoding_powerReduce (G : RMLeftReader F p q k A B E)
    (hdw₂ : q.dim * powerBits q.encDeg ≤ dw₂') (hC : G.toGenericLDRC.HasCompleteEncoding) :
    (G.powerReduce hdw₂).toGenericLDRC.HasCompleteEncoding := by
  intro f hf
  obtain ⟨CA, CB, hCA, hCB, hEdge⟩ := hC f hf
  choose CA' hCA'_enc hCA'_eq using fun a => exists_powerReduceCodeword hdw₂ (hCA a)
  exact ⟨CA', CB, hCA'_enc, hCB, fun e =>
    ⟨by simpa [RMLeftReader.powerReduce, RMLeftReader.toGenericLDRC,
        BipartiteConstraintGraph.satisfiesEdge_iff, hCA'_eq] using (hEdge e).1,
      fun i => by
        simpa [RMLeftReader.powerReduce, RMLeftReader.toGenericLDRC, hCA'_eq] using (hEdge e).2 i⟩⟩

/-- Power reduction preserves list-decoding soundness of `RMLeftReader` verbatim. -/
theorem RMLeftReader.hasListDecoding_powerReduce [Fintype E] (G : RMLeftReader F p q k A B E)
    (hdw₂ : q.dim * powerBits q.encDeg ≤ dw₂') (hdeg : dw₂' * q.encDeg ≤ q.decDeg)
    {δmin errMul : ℝ} {lmax : ℝ → ℕ} (hL : G.toGenericLDRC.HasListDecoding δmin errMul lmax) :
    (G.powerReduce hdw₂).toGenericLDRC.HasListDecoding δmin errMul lmax :=
  hL.of_leftPullback rfl fun _ _ CA' => ⟨fun a => powerPullbackCodeword hdeg (CA' a), fun e he => by
    simpa [RMLeftReader.powerReduce, RMLeftReader.toGenericLDRC,
      BipartiteConstraintGraph.satisfiesEdge_iff] using he⟩

/-- **Power reduction on `RMLeftPointReader`** (TR08-071 Section 12 / Lemma 8.4(2)). -/
@[expose] def RMLeftPointReader.powerReduce (G : RMLeftPointReader F p q k A B E)
    (hdw₂ : q.dim * powerBits q.encDeg ≤ dw₂') :
    RMLeftPointReader F p (q.powerReduce dw₂' hdw₂) k A B E :=
  { base := G.base.powerReduce hdw₂, pnt := G.pnt }

/-- Power reduction preserves completeness of `RMLeftPointReader`. -/
theorem RMLeftPointReader.hasCompleteEncoding_powerReduce (G : RMLeftPointReader F p q k A B E)
    (hdw₂ : q.dim * powerBits q.encDeg ≤ dw₂') (hC : G.toGenericLDRC.HasCompleteEncoding) :
    (G.powerReduce hdw₂).toGenericLDRC.HasCompleteEncoding := by
  intro f hf
  obtain ⟨CA, CB, hCA, hCB, hEdge⟩ := hC f hf
  choose CA' hCA'_enc hCA'_eq using fun a => exists_powerReduceCodeword hdw₂ (hCA a)
  exact ⟨CA', CB, hCA'_enc, hCB, fun e =>
    ⟨by simpa [RMLeftPointReader.powerReduce, RMLeftReader.powerReduce,
        RMLeftPointReader.toGenericLDRC, RMLeftReader.toGenericLDRC,
        BipartiteConstraintGraph.satisfiesEdge_iff, hCA'_eq] using (hEdge e).1,
      fun i => by simpa [RMLeftPointReader.powerReduce, RMLeftReader.powerReduce,
        RMLeftPointReader.toGenericLDRC, RMLeftReader.toGenericLDRC, hCA'_eq] using (hEdge e).2.1 i,
      (hEdge e).2.2⟩⟩

/-- Power reduction preserves list-decoding soundness of `RMLeftPointReader` verbatim. -/
theorem RMLeftPointReader.hasListDecoding_powerReduce [Fintype E]
    (G : RMLeftPointReader F p q k A B E)
    (hdw₂ : q.dim * powerBits q.encDeg ≤ dw₂') (hdeg : dw₂' * q.encDeg ≤ q.decDeg)
    {δmin errMul : ℝ} {lmax : ℝ → ℕ} (hL : G.toGenericLDRC.HasListDecoding δmin errMul lmax) :
    (G.powerReduce hdw₂).toGenericLDRC.HasListDecoding δmin errMul lmax :=
  hL.of_leftPullback rfl fun _ _ CA' => ⟨fun a => powerPullbackCodeword hdeg (CA' a), fun e he => by
    simpa [RMLeftPointReader.powerReduce, RMLeftReader.powerReduce,
      RMLeftPointReader.toGenericLDRC, RMLeftReader.toGenericLDRC,
      BipartiteConstraintGraph.satisfiesEdge_iff] using he⟩

end PowerReduction

/-! ### Right degree reduction (TR08-071 Section 13 / Lemma 8.5) -/

section RightDegreeReduction

variable {D R A B E Ω LA LB D_H : Type*}

/-- Edges incident to right vertex `b` in a bipartite constraint graph. -/
abbrev InEdge (G : BipartiteConstraintGraph A B E Ω LA LB) (b : B) : Type _ :=
  {e : E // G.dst e = b}

/-- Right-degree-reduced bipartite constraint graph (TR08-071 Section 13). -/
@[expose] def BipartiteConstraintGraph.rightDegreeReduce
    (G : BipartiteConstraintGraph A B E Ω LA LB) (H : (b : B) → RotationMap (InEdge G b) D_H) :
    BipartiteConstraintGraph A ((b : B) × InEdge G b) (E × D_H) Ω LA LB where
  src e' := G.src e'.1
  dst e' := ⟨G.dst e'.1, (H (G.dst e'.1)).neighbor ⟨e'.1, rfl⟩ e'.2⟩
  sat := G.sat
  label e' := G.label e'.1
  proj := G.proj

/-- Explicit right-incidence bijection `B' × D_H ≃ E × D_H` witnessing strict
`|D_H|`-right-regularity of `G.rightDegreeReduce H`. -/
def rightDegreeReduceIncEquiv (G : BipartiteConstraintGraph A B E Ω LA LB)
    (H : (b : B) → RotationMap (InEdge G b) D_H) :
    (((b : B) × InEdge G b) × D_H) ≃ E × D_H where
  toFun := fun ⟨⟨b, v⟩, d⟩ => let q := (H b).rot (v, d); (q.1.val, q.2)
  invFun := fun ⟨e, d⟩ => let q := (H (G.dst e)).rot (⟨e, rfl⟩, d); (⟨G.dst e, q.1⟩, q.2)
  left_inv := fun ⟨⟨b, v⟩, d⟩ => by
    dsimp only; generalize hq : (H b).rot (v, d) = q; rcases q with ⟨⟨e, rfl⟩, d'⟩
    have hinv : (H (G.dst e)).rot (⟨e, rfl⟩, d') = (v, d) := by rw [← hq, (H (G.dst e)).rot_rot]
    simp [hinv]
  right_inv := fun ⟨e, d⟩ => by
    dsimp only; generalize hq : (H (G.dst e)).rot (⟨e, rfl⟩, d) = q; rcases q with ⟨v, d'⟩
    have hinv : (H (G.dst e)).rot (v, d') = (⟨e, rfl⟩, d) := by rw [← hq, (H (G.dst e)).rot_rot]
    simp [hinv]

/-- Defining equation for `rightDegreeReduceIncEquiv`. -/
@[scoped grind =]
theorem rightDegreeReduceIncEquiv_apply (G : BipartiteConstraintGraph A B E Ω LA LB)
    (H : (b : B) → RotationMap (InEdge G b) D_H) (b : B) (v : InEdge G b) (d : D_H) :
    rightDegreeReduceIncEquiv G H (⟨b, v⟩, d) =
      let q := (H b).rot (v, d); (q.1.val, q.2) := by rfl

/-- Every edge emitted by `rightDegreeReduceIncEquiv (b', d)` ends at `b'`. -/
@[simp, scoped grind =]
theorem dst_rightDegreeReduceIncEquiv (G : BipartiteConstraintGraph A B E Ω LA LB)
    (H : (b : B) → RotationMap (InEdge G b) D_H) (b' : (b : B) × InEdge G b) (d : D_H) :
    (G.rightDegreeReduce H).dst (rightDegreeReduceIncEquiv G H (b', d)) = b' := by
  rcases b' with ⟨b, v⟩
  simp only [rightDegreeReduceIncEquiv, BipartiteConstraintGraph.rightDegreeReduce,
    Equiv.coe_fn_mk]
  generalize hq : (H b).rot (v, d) = q; rcases q with ⟨⟨e, rfl⟩, d'⟩
  have hinv : (H (G.dst e)).rot (⟨e, rfl⟩, d') = (v, d) := by rw [← hq, (H (G.dst e)).rot_rot]
  simp [RotationMap.neighbor, hinv]

/-- `G.rightDegreeReduce H` is strictly `|D_H|`-right-regular unconditionally. -/
theorem isRightRegular_rightDegreeReduce [Fintype E] [Fintype D_H] [DecidableEq B] [DecidableEq E]
    (G : BipartiteConstraintGraph A B E Ω LA LB) (H : (b : B) → RotationMap (InEdge G b) D_H) :
    (G.rightDegreeReduce H).IsRightRegular (Fintype.card D_H) := by
  intro b'
  refine (Finset.card_bij (fun d _ => rightDegreeReduceIncEquiv G H (b', d))
    (fun d _ => mem_filter.mpr ⟨mem_univ _, dst_rightDegreeReduceIncEquiv G H b' d⟩)
    (fun _ _ _ _ h => congrArg Prod.snd ((rightDegreeReduceIncEquiv G H).injective h))
    (fun e' he' => ?_)).symm.trans Finset.card_univ
  refine ⟨((rightDegreeReduceIncEquiv G H).symm e').2, mem_univ _, ?_⟩
  have h1 : ((rightDegreeReduceIncEquiv G H).symm e').1 = b' := by
    rw [← (mem_filter.mp he').2]
    conv_rhs => rw [← (rightDegreeReduceIncEquiv G H).apply_symm_apply e']
    exact (dst_rightDegreeReduceIncEquiv G H _ _).symm
  conv_lhs => rw [← h1]
  exact (rightDegreeReduceIncEquiv G H).apply_symm_apply e'

/-- Right degree reduction on `GenericLDRC` (TR08-071 Section 13). -/
@[expose] def GenericLDRC.rightDegreeReduce (L : GenericLDRC D R A B E Ω LA LB)
    (H : (b : B) → RotationMap (InEdge L.graph b) D_H) :
    GenericLDRC D R A ((b : B) × InEdge L.graph b) (E × D_H) Ω LA LB where
  domain := L.domain
  graph := L.graph.rightDegreeReduce H
  encA := L.encA
  encB := L.encB
  read e' := L.read e'.1

/-- Right degree reduction preserves completeness. -/
theorem hasCompleteEncoding_rightDegreeReduce (L : GenericLDRC D R A B E Ω LA LB)
    (H : (b : B) → RotationMap (InEdge L.graph b) D_H) (hC : L.HasCompleteEncoding) :
    (L.rightDegreeReduce H).HasCompleteEncoding := by
  intro f hf
  obtain ⟨CA, CB, hCA, hCB, hEdge⟩ := hC f hf
  exact ⟨CA, fun b' => CB b'.1, hCA, fun b' => hCB b'.1, fun ⟨e, _⟩ => hEdge e⟩

/-- **Expander-mixing bound on light-label matches** (TR08-071 Prop. 13.1). -/
theorem expander_lightMatches_le {V : Type*} [Fintype V] [Fintype D_H] [DecidableEq LB]
    (H : RotationMap V D_H) (vote rightLab : V → LB) {δ lam : ℝ}
    (hδ : 0 ≤ δ) (hlam : H.spectralExpansion ≤ lam) :
    (#{p : V × D_H | vote p.1 = rightLab (H.neighbor p.1 p.2) ∧
        rightLab (H.neighbor p.1 p.2) ∉ GenericLDRC.heavyVotes univ rightLab δ} : ℝ) ≤
      (δ + lam) * Fintype.card D_H * Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | _
  · simp [Fintype.card_eq_zero]
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hlam0 : 0 ≤ lam := H.spectralExpansion_nonneg.trans hlam
  let light : Finset LB := (univ.image rightLab) \ GenericLDRC.heavyVotes univ rightLab δ
  let S (σ : LB) : Finset V := univ.filter fun u => vote u = σ
  let T (σ : LB) : Finset V := univ.filter fun v => rightLab v = σ
  have hcard : (#{p : V × D_H | vote p.1 = rightLab (H.neighbor p.1 p.2) ∧
      rightLab (H.neighbor p.1 p.2) ∉ GenericLDRC.heavyVotes univ rightLab δ} : ℝ) ≤
      ∑ σ ∈ light, (#(H.interedges (S σ) (T σ)) : ℝ) := by
    refine mod_cast (card_le_card fun p hp => ?_).trans card_biUnion_le
    obtain ⟨heq, hnh⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨rightLab (H.neighbor p.1 p.2),
      mem_sdiff.mpr ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, hnh⟩,
      H.mem_interedges.mpr ⟨mem_filter.mpr ⟨mem_univ _, heq⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
  have hmix (σ : LB) (hσ : σ ∈ light) : (#(H.interedges (S σ) (T σ)) : ℝ) ≤
      δ * Fintype.card D_H * #(S σ) +
        lam * Fintype.card D_H * (√(#(S σ) : ℝ) * √(#(T σ) : ℝ)) := by
    obtain ⟨v, _, hv⟩ := mem_image.mp (mem_sdiff.mp hσ).1
    have hTlt : (#(T σ) : ℝ) < δ * Fintype.card V := lt_of_not_ge fun h => (mem_sdiff.mp hσ).2
      ((GenericLDRC.mem_heavyVotes ..).mpr ⟨⟨v, mem_univ _, hv⟩, by simpa [T] using h⟩)
    have hm := (le_abs_self _).trans (H.abs_card_interedges_sub_le_mul_sqrt (S σ) (T σ))
    have h1 : (Fintype.card D_H : ℝ) * #(S σ) * #(T σ) / Fintype.card V ≤
        δ * Fintype.card D_H * #(S σ) := (div_le_iff₀ hVpos).mpr <| by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card D_H))
        (Nat.cast_nonneg (α := ℝ) #(S σ)), hTlt]
    have h2 : H.spectralExpansion * Fintype.card D_H * √((#(S σ) : ℝ) * #(T σ)) ≤
        lam * Fintype.card D_H * (√(#(S σ) : ℝ) * √(#(T σ) : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]; gcongr
    linarith
  have hdisj (f : V → LB) :
      ∑ σ ∈ light, (#(univ.filter fun v => f v = σ) : ℝ) ≤ Fintype.card V := by
    refine mod_cast (le_of_eq (card_biUnion fun _ _ _ _ hne =>
      disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)).symm).trans (card_le_univ _)
  have hcs : ∑ σ ∈ light, √(#(S σ) : ℝ) * √(#(T σ) : ℝ) ≤ Fintype.card V := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt light (fun σ => √(#(S σ) : ℝ)) (fun σ => √(#(T σ) : ℝ))
    simp only [Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    exact h1.trans <| (mul_le_mul (Real.sqrt_le_sqrt (hdisj vote))
      (Real.sqrt_le_sqrt (hdisj rightLab)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg _))
  calc _ ≤ ∑ σ ∈ light, (#(H.interedges (S σ) (T σ)) : ℝ) := hcard
    _ ≤ δ * Fintype.card D_H * (∑ σ ∈ light, (#(S σ) : ℝ)) +
          lam * Fintype.card D_H * (∑ σ ∈ light, √(#(S σ) : ℝ) * √(#(T σ) : ℝ)) := by
        simpa only [sum_add_distrib, ← mul_sum] using sum_le_sum hmix
    _ ≤ δ * Fintype.card D_H * Fintype.card V + lam * Fintype.card D_H * Fintype.card V := by
        have := hdisj vote; gcongr
    _ = (δ + lam) * Fintype.card D_H * Fintype.card V := by ring

/-- Global light-label edge bound on `G.rightDegreeReduce H` (summing TR08-071 Prop. 13.1). -/
theorem badEdge_lightRight_le [Fintype E] [Fintype D_H] [DecidableEq B] [DecidableEq LB]
    (G : BipartiteConstraintGraph A B E Ω LA LB) (H : (b : B) → RotationMap (InEdge G b) D_H)
    (CA : A → LA) (CB' : ((b : B) × InEdge G b) → LB) {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ b : B, (H b).spectralExpansion ≤ lam) :
    (open Classical in
      (#{p : E × D_H | (G.rightDegreeReduce H).SatisfiesEdge CA CB' p ∧
          CB' ((G.rightDegreeReduce H).dst p) ∉
            GenericLDRC.heavyVotes (univ : Finset (InEdge G (G.dst p.1)))
              (fun v => CB' ⟨G.dst p.1, v⟩) δ} : ℝ)) ≤
      (δ + lam) * Fintype.card D_H * Fintype.card E := by
  classical
  let imgB : Finset B := univ.image G.dst
  let heavy (b : B) := GenericLDRC.heavyVotes (univ : Finset (InEdge G b)) (fun v => CB' ⟨b, v⟩) δ
  let bad1 : Finset (E × D_H) := univ.filter fun p =>
    (G.rightDegreeReduce H).SatisfiesEdge CA CB' p ∧
      CB' ((G.rightDegreeReduce H).dst p) ∉ heavy (G.dst p.1)
  have hpart : #bad1 ≤ ∑ b ∈ imgB, #{q : InEdge G b × D_H |
      G.proj (G.src q.1.val) (CA (G.src q.1.val)) (G.label q.1.val) =
        CB' ⟨b, (H b).neighbor q.1 q.2⟩ ∧ CB' ⟨b, (H b).neighbor q.1 q.2⟩ ∉ heavy b} := by
    rw [card_eq_sum_card_fiberwise (f := fun p : E × D_H => G.dst p.1) (t := imgB)
      (fun p _ => mem_image.mpr ⟨p.1, mem_univ _, rfl⟩)]
    refine sum_le_sum fun b _ =>
      Finset.card_le_card_of_surjOn (fun q : InEdge G b × D_H => (q.1.val, q.2)) fun p hp => ?_
    obtain ⟨hp1, hdb⟩ := mem_filter.mp hp; obtain ⟨hsat, hnh⟩ := (mem_filter.mp hp1).2
    refine ⟨(⟨p.1, hdb⟩, p.2), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · cases hdb; simpa [BipartiteConstraintGraph.rightDegreeReduce] using hsat.2
    · cases hdb; simpa [BipartiteConstraintGraph.rightDegreeReduce] using hnh
  have hsumV : ∑ b ∈ imgB, (Fintype.card (InEdge G b) : ℝ) = Fintype.card E := by
    simpa [Fintype.card_subtype] using congrArg (Nat.cast (R := ℝ))
      (card_eq_sum_card_fiberwise (f := G.dst) (t := imgB) (s := univ)
        (fun e _ => mem_image.mpr ⟨e, mem_univ _, rfl⟩)).symm
  have hpartR : (#bad1 : ℝ) ≤ ∑ b ∈ imgB, (#{q : InEdge G b × D_H |
      G.proj (G.src q.1.val) (CA (G.src q.1.val)) (G.label q.1.val) =
        CB' ⟨b, (H b).neighbor q.1 q.2⟩ ∧ CB' ⟨b, (H b).neighbor q.1 q.2⟩ ∉ heavy b} : ℝ) := by
    exact_mod_cast hpart
  convert hpartR.trans <| (sum_le_sum fun b _ => expander_lightMatches_le (H b)
    (fun u => G.proj (G.src u.val) (CA (G.src u.val)) (G.label u.val))
    (fun v => CB' ⟨b, v⟩) hδ (hspec b)).trans_eq (by rw [← mul_sum, hsumV]) using 2

/-- **List-decoding preservation under right degree reduction** (TR08-071 Lemma 13.3). -/
theorem hasListDecoding_rightDegreeReduce [Fintype E] [Nonempty E] [Fintype D_H] [Nonempty D_H]
    (L : GenericLDRC D R A B E Ω LA LB) (H : (b : B) → RotationMap (InEdge L.graph b) D_H)
    {δmin errMul lam : ℝ} {lmax : ℝ → ℕ}
    (hL : L.HasListDecoding δmin errMul lmax) (hδmin : 0 < δmin)
    (hspec : open Classical in ∀ b : B, (H b).spectralExpansion ≤ lam) :
    (L.rightDegreeReduce H).HasListDecoding (max (Real.sqrt δmin) lam) (errMul + 2)
      (fun δ => ⌊1 / δ⌋₊ * lmax (δ ^ 2)) := by
  classical
  intro CB' δ hδge hδ1
  have hsqrt : Real.sqrt δmin ≤ δ := (le_max_left _ _).trans hδge
  have hlam : lam ≤ δ := (le_max_right _ _).trans hδge
  have hδ0 : 0 < δ := lt_of_lt_of_le (Real.sqrt_pos.mpr hδmin) hsqrt
  have hδsq : δmin ≤ δ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg δmin) hsqrt
    rwa [Real.mul_self_sqrt hδmin.le, ← sq] at this
  rcases isEmpty_or_nonempty (A → LA) with hEmpty | ⟨⟨CA₀⟩⟩
  · exact ⟨∅, by simp, by simp, fun CA => (hEmpty.false CA).elim⟩
  let σ₀ : LB := CB' ⟨L.graph.dst (Classical.arbitrary E), ⟨Classical.arbitrary E, rfl⟩⟩
  obtain ⟨list₀, _, _, herr₀⟩ := hL (fun _ => σ₀) hδsq (by nlinarith)
  have hMul : 0 ≤ errMul := nonneg_of_mul_nonneg_left
    ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (herr₀ CA₀)) (sq_pos_of_pos hδ0)
  let heavy (b : B) :=
    GenericLDRC.heavyVotes (univ : Finset (InEdge L.graph b)) (fun v => CB' ⟨b, v⟩) δ
  obtain ⟨list, hdec, hcard, hheavyErr⟩ := GenericLDRC.exists_list_of_heavyLabels hL hMul heavy
    hδ0 hδsq hδ1 (fun b => GenericLDRC.card_heavyVotes_le _ _ hδ0)
  refine ⟨list, hdec, hcard, fun CA => ?_⟩
  have hEposR : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hDposR : (0 : ℝ) < Fintype.card D_H := Nat.cast_pos.mpr Fintype.card_pos
  let bad1 : Finset (E × D_H) := univ.filter fun p =>
    (L.graph.rightDegreeReduce H).SatisfiesEdge CA CB' p ∧
      CB' ((L.graph.rightDegreeReduce H).dst p) ∉ heavy (L.graph.dst p.1)
  have hbad1 : (#bad1 : ℝ) ≤ (δ + lam) * Fintype.card D_H * Fintype.card E := by
    convert badEdge_lightRight_le L.graph H CA CB' hδ0.le hspec using 2
  have hcnt : (#((L.rightDegreeReduce H).badEdges CA CB' list) : ℝ) ≤
      (#bad1 : ℝ) + (#(L.heavyBadEdges heavy CA list) : ℝ) * Fintype.card D_H := by
    have h : #((L.rightDegreeReduce H).badEdges CA CB' list) ≤
        #bad1 + #(L.heavyBadEdges heavy CA list ×ˢ (univ : Finset D_H)) :=
      (card_le_card fun p hp => by
        obtain ⟨hsat, hno⟩ := ((L.rightDegreeReduce H).mem_badEdges ..).mp hp
        by_cases hm : CB' ((L.graph.rightDegreeReduce H).dst p) ∈ heavy (L.graph.dst p.1)
        · exact mem_union_right _ (mem_product.mpr ⟨(L.mem_heavyBadEdges ..).mpr
            ⟨_, hm, hsat.1, hsat.2, hno⟩, mem_univ _⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hsat, hm⟩)).trans (card_union_le _ _)
    rw [card_product, card_univ] at h; exact_mod_cast h
  rw [GenericLDRC.badEdgeFrac, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
  have hbad2D := mul_le_mul_of_nonneg_right (hheavyErr CA) hDposR.le
  nlinarith [mul_pos hDposR hEposR, hlam]

/-! #### Right degree reduction lifts on all four Reed–Muller reader types -/

section ReaderLifts

variable {F : Type*} [Field F] {p q : RMParams} {k depth : ℕ}

/-- Right degree reduction on `RMLeftReader` (TR08-071 Lemma 8.5(1)). -/
@[expose] def RMLeftReader.rightDegreeReduce (G : RMLeftReader F p q k A B E)
    (H : (b : B) → RotationMap (InEdge G.toGenericLDRC.graph b) D_H) :
    RMLeftReader F p q k A ((b : B) × InEdge G.toGenericLDRC.graph b) (E × D_H) :=
  { src := fun e' => G.src e'.1
    dst := fun e' => ⟨G.dst e'.1, (H (G.dst e'.1)).neighbor ⟨e'.1, rfl⟩ e'.2⟩
    label := fun e' => G.label e'.1, tup := G.tup, evalPts := G.evalPts }

/-- `RMLeftReader.rightDegreeReduce` commutes with `toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMLeftReader.toGenericLDRC_rightDegreeReduce (G : RMLeftReader F p q k A B E)
    (H : (b : B) → RotationMap (InEdge G.toGenericLDRC.graph b) D_H) :
    (G.rightDegreeReduce H).toGenericLDRC = G.toGenericLDRC.rightDegreeReduce H := by rfl

/-- Right degree reduction on `RMLeftPointReader` (TR08-071 Lemma 8.5(3)). -/
@[expose] def RMLeftPointReader.rightDegreeReduce (G : RMLeftPointReader F p q k A B E)
    (H : (b : B) → RotationMap (InEdge G.toGenericLDRC.graph b) D_H) :
    RMLeftPointReader F p q k A ((b : B) × InEdge G.toGenericLDRC.graph b) (E × D_H) :=
  { base := G.base.rightDegreeReduce H, pnt := fun b' => G.pnt b'.1 }

/-- `RMLeftPointReader.rightDegreeReduce` commutes with `toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMLeftPointReader.toGenericLDRC_rightDegreeReduce (G : RMLeftPointReader F p q k A B E)
    (H : (b : B) → RotationMap (InEdge G.toGenericLDRC.graph b) D_H) :
    (G.rightDegreeReduce H).toGenericLDRC = G.toGenericLDRC.rightDegreeReduce H := by rfl

/-- Right degree reduction on `RMRightReader` (TR08-071 Lemma 8.5(4)). -/
@[expose] def RMRightReader.rightDegreeReduce (G : RMRightReader F p q k depth A B E Ω)
    (H : (b : B) → RotationMap (InEdge G.toGenericLDRC.graph b) D_H) :
    RMRightReader F p q k depth A ((b : B) × InEdge G.toGenericLDRC.graph b) (E × D_H) Ω :=
  { src := fun e' => G.src e'.1
    dst := fun e' => ⟨G.dst e'.1, (H (G.dst e'.1)).neighbor ⟨e'.1, rfl⟩ e'.2⟩
    label := fun e' => G.label e'.1, tree := G.tree, tup := fun b' => G.tup b'.1
    evalPts := G.evalPts }

/-- `RMRightReader.rightDegreeReduce` commutes with `toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMRightReader.toGenericLDRC_rightDegreeReduce (G : RMRightReader F p q k depth A B E Ω)
    (H : (b : B) → RotationMap (InEdge G.toGenericLDRC.graph b) D_H) :
    (G.rightDegreeReduce H).toGenericLDRC = G.toGenericLDRC.rightDegreeReduce H := by rfl

/-- Right degree reduction on `RMRightPointReader` (TR08-071 Lemma 8.5(5)). -/
@[expose] def RMRightPointReader.rightDegreeReduce (G : RMRightPointReader F p q k depth A B E Ω)
    (H : (b : B) → RotationMap (InEdge G.toGenericLDRC.graph b) D_H) :
    RMRightPointReader F p q k depth A ((b : B) × InEdge G.toGenericLDRC.graph b) (E × D_H) Ω :=
  { base := G.base.rightDegreeReduce H, rootLeaf := G.rootLeaf, pnt := G.pnt
    root_shared := G.root_shared }

/-- `RMRightPointReader.rightDegreeReduce` commutes with `toGenericLDRC`. -/
@[simp, scoped grind =]
theorem RMRightPointReader.toGenericLDRC_rightDegreeReduce
    (G : RMRightPointReader F p q k depth A B E Ω)
    (H : (b : B) → RotationMap (InEdge G.toGenericLDRC.graph b) D_H) :
    (G.rightDegreeReduce H).toGenericLDRC = G.toGenericLDRC.rightDegreeReduce H := by rfl

end ReaderLifts

end RightDegreeReduction

/-! ### Sunflowers / switching sides (TR08-071 Section 14 / Lemma 8.6) -/

section Sunflowers

variable {F : Type*} [Field F] {p q : RMParams} {k : ℕ} {A B E Ω : Type*}

/-- **Switching sides (`RM-LR → RM-RR`)** via depth-`1` sunflowers (TR08-071 Sec. 14.1). -/
@[expose] def RMLeftReader.toSunflowers (G : RMLeftReader F p q k A B E) (inc : B × Ω ≃ E) :
    RMRightReader F p q k 1 B A E Ω :=
  { src := G.dst, dst := G.src, label := fun e => (inc.symm e).2
    tree := fun b => { ancestor := fun _ _ => 0, point := fun ξ _ => G.label (inc (b, ξ)) }
    tup := G.tup, evalPts := G.evalPts }

private theorem sunflower_inc_fst (dst : E → B) (inc : B × Ω ≃ E)
    (hinc : ∀ b ξ, dst (inc (b, ξ)) = b) (e : E) : (inc.symm e).1 = dst e := by
  have := hinc (inc.symm e).1 (inc.symm e).2; simpa [inc.apply_symm_apply] using this.symm

/-- The switched reader `G.toSunflowers inc` is strictly `|Ω|`-left-regular. -/
theorem RMLeftReader.isLeftRegular_toSunflowers [Fintype E] [Fintype Ω] [DecidableEq B]
    (G : RMLeftReader F p q k A B E) (inc : B × Ω ≃ E) (hinc : ∀ b ξ, G.dst (inc (b, ξ)) = b) :
    (G.toSunflowers inc).toGenericLDRC.graph.IsLeftRegular (Fintype.card Ω) := by
  intro b
  refine (Finset.card_bij (fun ξ _ => inc (b, ξ))
    (fun ξ _ => mem_filter.mpr ⟨mem_univ _, hinc b ξ⟩)
    (fun _ _ _ _ h => congrArg Prod.snd (inc.injective h))
    (fun e he => ?_)).symm.trans Finset.card_univ
  refine ⟨(inc.symm e).2, mem_univ _, ?_⟩
  have h1 : (inc.symm e).1 = b :=
    (sunflower_inc_fst G.dst inc hinc e).trans (by
      simpa [RMLeftReader.toSunflowers, RMRightReader.toGenericLDRC] using (mem_filter.mp he).2)
  conv_lhs => rw [← h1]
  exact inc.apply_symm_apply e

/-- Projected `B`-assignment of a sunflower left-assignment `CA'` via reference petal `ξ₀`. -/
def RMLeftReader.sunflowerProj (G : RMLeftReader F p q k A B E) (inc : B × Ω ≃ E) (ξ₀ : Ω)
    (CA' : B → Ω → RMCodeword F q.dim q.decDeg) (b : B) : F :=
  (CA' b ξ₀).val (G.label (inc (b, ξ₀)))

/-- Defining equation for `RMLeftReader.sunflowerProj`. -/
@[simp, scoped grind =]
theorem RMLeftReader.sunflowerProj_def (G : RMLeftReader F p q k A B E) (inc : B × Ω ≃ E) (ξ₀ : Ω)
    (CA' : B → Ω → RMCodeword F q.dim q.decDeg) (b : B) :
    G.sunflowerProj inc ξ₀ CA' b = (CA' b ξ₀).val (G.label (inc (b, ξ₀))) := by rfl

/-- **TR08-071 Prop. 14.1**: edge satisfaction in `G.toSunflowers inc` implies satisfaction in `G`
under `(CB', G.sunflowerProj inc ξ₀ CA')`. -/
theorem RMLeftReader.satisfiesEdge_of_toSunflowers (G : RMLeftReader F p q k A B E)
    (inc : B × Ω ≃ E) (hinc : ∀ b ξ, G.dst (inc (b, ξ)) = b) (ξ₀ : Ω)
    (CA' : B → Ω → RMCodeword F q.dim q.decDeg) (CB' : A → RMCodeword F q.dim q.decDeg) (e : E)
    (hsat : (G.toSunflowers inc).toGenericLDRC.graph.SatisfiesEdge CA' CB' e) :
    G.toGenericLDRC.graph.SatisfiesEdge CB' (G.sunflowerProj inc ξ₀ CA') e := by
  obtain ⟨htree, hproj⟩ := (RMRightReader.satisfiesEdge_toGenericLDRC _ _ _ _).mp hsat
  have hpair : inc (G.dst e, (inc.symm e).2) = e := by
    rw [← sunflower_inc_fst G.dst inc hinc e, Prod.mk.eta, inc.apply_symm_apply]
  have hag := htree 0 (inc.symm e).2 ξ₀ rfl
  simp only [RMLeftReader.toSunflowers] at hag hproj; rw [hpair, hproj] at hag
  exact (G.satisfiesEdge_toGenericLDRC CB' (G.sunflowerProj inc ξ₀ CA') e).mpr hag

/-- Complete encoding satisfaction helper for `G.toSunflowers inc`. -/
theorem RMLeftReader.satisfiesEdge_toSunflowers_of_complete (G : RMLeftReader F p q k A B E)
    (inc : B × Ω ≃ E) (hinc : ∀ b ξ, G.dst (inc (b, ξ)) = b)
    {CA : A → RMCodeword F q.dim q.decDeg} {CB : B → F}
    (hsat : ∀ e : E, G.toGenericLDRC.graph.SatisfiesEdge CA CB e) (e : E) :
    (G.toSunflowers inc).toGenericLDRC.graph.SatisfiesEdge
      (fun b ξ => CA (G.src (inc (b, ξ)))) CA e := by
  refine (RMRightReader.satisfiesEdge_toGenericLDRC _ _ _ _).mpr ⟨fun _ ξ₁ ξ₂ _ => ?_, ?_⟩
  · have h1 := (G.satisfiesEdge_toGenericLDRC CA CB _).mp (hsat (inc (G.dst e, ξ₁)))
    have h2 := (G.satisfiesEdge_toGenericLDRC CA CB _).mp (hsat (inc (G.dst e, ξ₂)))
    simp only [RMLeftReader.toSunflowers, hinc] at h1 h2 ⊢; exact h1.trans h2.symm
  · simp only [RMLeftReader.toSunflowers]
    rw [← sunflower_inc_fst G.dst inc hinc e, Prod.mk.eta, inc.apply_symm_apply]

/-- Switching sides preserves completeness of `RMLeftReader` (TR08-071 Lemma 14.2). -/
theorem RMLeftReader.hasCompleteEncoding_toSunflowers (G : RMLeftReader F p q k A B E)
    (inc : B × Ω ≃ E) (hinc : ∀ b ξ, G.dst (inc (b, ξ)) = b)
    (hC : G.toGenericLDRC.HasCompleteEncoding) :
    (G.toSunflowers inc).toGenericLDRC.HasCompleteEncoding := by
  intro f hf
  obtain ⟨CA, CB, hCA, _, hEdge⟩ := hC f hf
  exact ⟨fun b ξ => CA (G.src (inc (b, ξ))), CA, fun _ _ => hCA _, hCA, fun e =>
    ⟨G.satisfiesEdge_toSunflowers_of_complete inc hinc (fun e' => (hEdge e').1) e, (hEdge e).2⟩⟩

/-- **TR08-071 Lemma 14.2 / Lemma 8.6(1)**: switching sides preserves list-decoding soundness of
`RMLeftReader`. -/
theorem RMLeftReader.hasListDecoding_toSunflowers [Fintype E] [Nonempty E]
    (G : RMLeftReader F p q k A B E) (inc : B × Ω ≃ E) (hinc : ∀ b ξ, G.dst (inc (b, ξ)) = b)
    {δmin errMul : ℝ} {lmax : ℝ → ℕ} (hL : G.toGenericLDRC.HasListDecoding δmin errMul lmax)
    (hδmin : 0 < δmin) :
    (G.toSunflowers inc).toGenericLDRC.HasListDecoding (Real.sqrt δmin) (errMul + 1)
      (fun δ => ⌊1 / δ⌋₊ * lmax (δ ^ 2)) := by
  let ξ₀ : Ω := (inc.symm (Classical.arbitrary E)).2
  refine hL.of_sideSwap hδmin rfl fun CA' =>
    ⟨G.sunflowerProj inc ξ₀ CA', fun CB' list e he => ?_⟩
  obtain ⟨hsat, hno⟩ := ((G.toSunflowers inc).toGenericLDRC.mem_badEdges ..).mp he
  exact (G.toGenericLDRC.mem_badEdges ..).mpr
    ⟨G.satisfiesEdge_of_toSunflowers inc hinc ξ₀ CA' CB' e hsat, hno⟩

/-- **Switching sides (`RM-LPR → RM-RPR`)** (TR08-071 Section 14.2 / Lemma 8.6(2)). -/
@[expose] def RMLeftPointReader.toSunflowers (G : RMLeftPointReader F p q k A B E)
    (inc : B × Ω ≃ E) (ξ₀ : Ω) : RMRightPointReader F p q k 0 B A E Ω :=
  { base := G.base.toSunflowers inc, rootLeaf := ξ₀, pnt := G.pnt, root_shared := fun _ _ => rfl }

/-- Switching sides preserves completeness of `RMLeftPointReader` (TR08-071 Lemma 14.4). -/
theorem RMLeftPointReader.hasCompleteEncoding_toSunflowers (G : RMLeftPointReader F p q k A B E)
    (inc : B × Ω ≃ E) (hinc : ∀ b ξ, G.base.dst (inc (b, ξ)) = b) (ξ₀ : Ω)
    (hC : G.toGenericLDRC.HasCompleteEncoding) :
    (G.toSunflowers inc ξ₀).toGenericLDRC.HasCompleteEncoding := by
  intro f hf
  obtain ⟨CA, CB, hCA, _, hEdge⟩ := hC f hf
  refine ⟨fun b ξ => CA (G.base.src (inc (b, ξ))), CA, fun _ _ => hCA _, hCA, fun e =>
    ⟨G.base.satisfiesEdge_toSunflowers_of_complete inc hinc (fun e' => (hEdge e').1) e,
      (hEdge e).2.1, ?_⟩⟩
  have h1 := (G.base.satisfiesEdge_toGenericLDRC CA CB _).mp (hEdge (inc (G.base.dst e, ξ₀))).1
  simp only [RMLeftPointReader.toSunflowers, RMLeftReader.toSunflowers,
    RMRightPointReader.evalp_def, hinc] at h1 ⊢
  exact h1.trans (hEdge e).2.2

/-- **TR08-071 Lemma 14.4 / Lemma 8.6(2)**: switching sides preserves list-decoding soundness of
`RMLeftPointReader`. -/
theorem RMLeftPointReader.hasListDecoding_toSunflowers [Fintype E] [Nonempty E]
    (G : RMLeftPointReader F p q k A B E) (inc : B × Ω ≃ E)
    (hinc : ∀ b ξ, G.base.dst (inc (b, ξ)) = b) (ξ₀ : Ω) {δmin errMul : ℝ} {lmax : ℝ → ℕ}
    (hL : G.toGenericLDRC.HasListDecoding δmin errMul lmax) (hδmin : 0 < δmin) :
    (G.toSunflowers inc ξ₀).toGenericLDRC.HasListDecoding (Real.sqrt δmin) (errMul + 1)
      (fun δ => ⌊1 / δ⌋₊ * lmax (δ ^ 2)) := by
  refine hL.of_sideSwap hδmin rfl fun CA' =>
    ⟨G.base.sunflowerProj inc ξ₀ CA', fun CB' list e he => ?_⟩
  obtain ⟨hsat, hno⟩ := ((G.toSunflowers inc ξ₀).toGenericLDRC.mem_badEdges ..).mp he
  exact (G.toGenericLDRC.mem_badEdges ..).mpr
    ⟨G.base.satisfiesEdge_of_toSunflowers inc hinc ξ₀ CA' CB' e hsat, hno⟩

end Sunflowers

/-! ### Non-vacuity and boundary witnesses -/

private example : powerBits 0 = 0 ∧ powerBits 1 = 1 ∧ powerBits 5 = 3 := by
  simp only [powerBits_def]; decide

private example :
    let p : RMParams := ⟨1, 0, 0, le_rfl⟩
    let q : RMParams := ⟨1, 2, 4, by decide⟩
    let G : RMLeftReader ℚ p q 1 (Fin 2) ℕ (Fin 2) :=
      { src := id, dst := fun _ => 0, label := fun _ _ => 0
        tup := fun _ _ _ => 0, evalPts := fun _ _ => 0 }
    let σ (c : ℚ) : RMCodeword ℚ 1 4 :=
      ⟨fun _ => c, mem_reedMuller.mpr ⟨C c, by simp, funext fun _ => by simp⟩⟩
    G.toGenericLDRC.HasCompleteEncoding ∧
      G.toGenericLDRC.HasListDecoding (1 / 16) 1 (fun _ => 1) ∧
      (1 : ℝ) * (1 / 4) < 1 ∧
      (0 : ℝ) < G.toGenericLDRC.badEdgeFrac (fun a => if a = 0 then σ 1 else σ 0)
        (fun _ => 1) {fun _ => 0} := by
  intro p q G σ
  have hconst (d : ℕ) (c : ℚ) : (fun _ : Fin 1 → ℚ => c) ∈ reedMuller ℚ 1 d :=
    mem_reedMuller.mpr ⟨C c, by simp, funext fun _ => by simp⟩
  refine ⟨fun f _ => ⟨fun _ => σ (f (fun _ => 0)), fun _ => f (fun _ => 0),
      fun _ => hconst 2 _, fun _ => trivial, fun _ => ⟨⟨trivial, rfl⟩, fun _ => rfl⟩⟩,
    fun CB δ hδmin _ => ⟨{fun _ => CB 0},
      fun f hf => mem_singleton.mp hf ▸ hconst 0 _, by simp, fun CA => ?_⟩,
    by norm_num, ?_⟩
  · have h0 : G.toGenericLDRC.badEdges CA CB {fun _ => CB 0} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨hsat, hno⟩ := (G.toGenericLDRC.mem_badEdges ..).mp he
      exact hno _ (mem_singleton_self _) fun _ => (G.satisfiesEdge_toGenericLDRC ..).mp hsat
    rw [GenericLDRC.badEdgeFrac, h0, card_empty, Nat.cast_zero, zero_div]; linarith
  · have hmem : (0 : Fin 2) ∈ G.toGenericLDRC.badEdges
        (fun a => if a = 0 then σ 1 else σ 0) (fun _ => 1) {fun _ => 0} := by
      rw [GenericLDRC.mem_badEdges]
      refine ⟨(G.satisfiesEdge_toGenericLDRC ..).mpr (by simp [G, σ]), fun f hf hread => ?_⟩
      rw [mem_singleton.mp hf] at hread
      have h10 := hread 0
      simp [G, σ, RMLeftReader.toGenericLDRC] at h10
    have hpos : 0 < #(G.toGenericLDRC.badEdges
        (fun a => if a = 0 then σ 1 else σ 0) (fun _ => 1) {fun _ => 0}) :=
      Finset.card_pos.mpr ⟨0, hmem⟩
    rw [GenericLDRC.badEdgeFrac]; positivity

private example :
    let p : RMParams := ⟨1, 0, 0, le_rfl⟩
    let q : RMParams := ⟨1, 2, 4, by decide⟩
    let G : RMLeftReader ℚ p q 1 (Fin 2) Unit (Fin 2) :=
      { src := id, dst := fun _ => (), label := fun _ _ => 0
        tup := fun _ _ _ => 0, evalPts := fun _ _ => 0 }
    let hdw₂ : q.dim * powerBits q.encDeg ≤ 2 := by simp only [q, powerBits_def]; decide
    let inc : Unit × Fin 2 ≃ Fin 2 := Equiv.punitProd (Fin 2)
    (G.powerReduce hdw₂).toGenericLDRC.HasCompleteEncoding ∧
      (G.powerReduce hdw₂).toGenericLDRC.HasListDecoding (1 / 16) 1 (fun _ => 1) ∧
      (G.toSunflowers inc).toGenericLDRC.graph.IsLeftRegular 2 ∧
      (G.toSunflowers inc).toGenericLDRC.HasCompleteEncoding ∧
      (G.toSunflowers inc).toGenericLDRC.HasListDecoding (Real.sqrt (1 / 16)) (1 + 1)
        (fun δ => ⌊1 / δ⌋₊ * 1) ∧
      eval (powerEmbed 1 2 (fun _ => (3 : ℚ)))
        (powerReducePoly 1 2 ((X 0 : MvPolynomial (Fin 1) ℚ) ^ 2)) = 9 := by
  intro p q G hdw₂ inc
  have hc (d : ℕ) (c : ℚ) : (fun _ : Fin 1 → ℚ => c) ∈ reedMuller ℚ 1 d :=
    mem_reedMuller.mpr ⟨C c, by simp, funext fun _ => by simp⟩
  have hC : G.toGenericLDRC.HasCompleteEncoding := fun f _ =>
    ⟨fun _ => ⟨fun _ => f (fun _ => 0), hc 4 _⟩, fun _ => f (fun _ => 0),
      fun _ => hc 2 _, fun _ => trivial, fun _ => ⟨⟨trivial, rfl⟩, fun _ => rfl⟩⟩
  have hL : G.toGenericLDRC.HasListDecoding (1 / 16) 1 (fun _ => 1) := by
    intro CB δ hδmin _
    refine ⟨{fun _ => CB ()}, fun f hf => mem_singleton.mp hf ▸ hc 0 _, by simp, fun CA => ?_⟩
    have h0 : G.toGenericLDRC.badEdges CA CB {fun _ => CB ()} = ∅ := by
      ext e
      simp only [GenericLDRC.mem_badEdges, notMem_empty, iff_false]
      rintro ⟨hsat, hno⟩
      exact hno _ (mem_singleton_self _) fun _ => (G.satisfiesEdge_toGenericLDRC ..).mp hsat
    rw [GenericLDRC.badEdgeFrac, h0, card_empty, Nat.cast_zero, zero_div]; linarith
  refine ⟨G.hasCompleteEncoding_powerReduce hdw₂ hC,
    G.hasListDecoding_powerReduce hdw₂ (by decide) hL,
    G.isLeftRegular_toSunflowers inc (fun _ _ => rfl),
    G.hasCompleteEncoding_toSunflowers inc (fun _ _ => rfl) hC,
    G.hasListDecoding_toSunflowers inc (fun _ _ => rfl) hL (by norm_num), ?_⟩
  rw [eval_powerReducePoly 1 2
    ((by total_degree : ((X 0 : MvPolynomial (Fin 1) ℚ) ^ 2).totalDegree ≤ 2).trans_lt (by decide))]
  norm_num

end Cslib.PCP.Subconstant
