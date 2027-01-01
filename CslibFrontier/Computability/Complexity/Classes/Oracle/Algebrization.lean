/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Extension
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ExtensionValue
public import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani
import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
import CslibFrontier.Foundations.BooleanAnalysis.MultiquadraticExtension
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.RingTheory.Trace.Basic

/-!
# Any proof of `P = NP`, or of `P = RP`, needs non-algebrizing techniques

Aaronson and Wigderson ([AaronsonWigderson2009], Theorem 5.3) construct an oracle language `A`
and an extension of `A`, of degree at most two in each variable, such that `NP` relative to `A` is
not contained in `P` relative to the extension. The separating language is the unary length
language of `A`, which is in `NP` relative to `A`
(`Cslib.Complexity.unaryLengthLanguage_mem_NPWithOracle`). In the sense of their Definition 2.3,
the inclusion `NP ⊆ P` therefore does not algebrize: it fails when the containing class `P` alone
is given access to an extension of the oracle. So no argument that survives such access proves it.

The extension is accessed through its language under a naming of the finite fields
(`Cslib.Complexity.ExtensionOracle.language`; see
`CslibFrontier.Computability.Complexity.Classes.Oracle.Extension` for the encoding). One oracle and
one extension work for every naming, because the coefficients of the polynomials constructed here
are fixed by every automorphism of their field.

The language answers one bit of a value. The source's machines receive the whole value, and the
separation holds for them too: whole values are obtained from the language in polynomial time
(`CslibFrontier.Computability.Complexity.Classes.Oracle.ExtensionValue`).

## The construction

The oracle and its extension are assembled from one block for each length `n`: a set of accepted
words of length `n` and, for each finite field, a polynomial in `n` variables. The assembly
diagonalizes against the countably many clocked machines
(`Cslib.Complexity.ClockedOracleMachine`,
`Cslib.Complexity.exists_oracle_diagonal_of_blocks`).
At a length `n` where twice the square of the clock is below `2 ^ n`, a machine is run on `1ⁿ` with
the block empty. If it accepts, the block stays empty. Otherwise its requests name, over the various
fields, fewer than `2 ^ (n - 1)` points in `n` variables, even after closing each set of points
under the automorphisms of its field. By Lemma 4.5 of the source
(`Cslib.BitString.exists_card_le_forall_exists_mem_restrictDegree_two`) there is then a set of fewer
than half of the points of the cube such that all the other points can be accepted at once by
polynomials that vanish at the requested ones; averaging over the automorphisms with an element of
trace one makes their coefficients fixed. The machine receives the same answers and now rejects a
word of the language.

The source enumerates deterministic oracle machines with time bound `n ^ log n`. Here the
machines are those with polynomial clocks, which is what the statement about `P` needs.

## Randomized polynomial time

The proof of Theorem 5.3 in the source accepts a single point of the cube. The source remarks after
it that asking for `2 ^ (n - 1)`, rather than `2 ^ n`, to exceed the square of the clock lets a
randomized algorithm replace the nondeterministic one, so that `RP` relative to `A` is not contained
in `P` relative to the extension. The construction above is that of the remark, carried out once for
both separations: the oracle has, at every length, either no word or at least half of all words, so
asking about one random word decides its unary length language with one-sided error. The source's
further remark that `ZPP` can be put in place of `RP`, for which it omits the details, is not proved
here.

## Main results

* `Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithOracle_extension`: some oracle language
  and extension of it of degree at most two in each variable are such that the unary length language
  of the oracle is not in `P` relative to the extension.
* `Cslib.Complexity.exists_not_NPWithOracle_subset_PWithOracle_extension`: relative to them, `NP`
  with the oracle is not contained in `P` with the extension.
* `Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithFunctionOracle_valueOracle`,
  `Cslib.Complexity.exists_not_NPWithOracle_subset_PWithFunctionOracle_valueOracle`: the same two
  statements when each request receives the whole value at a point.
* `Cslib.Complexity.exists_not_RPWithOracle_subset_PWithOracle_extension`: some oracle language and
  extension of it are such that `RP` with the oracle is not contained in `P` with the extension.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Theorem 5.3, the remark after its proof, and Lemma 4.5.
-/

public section

open MvPolynomial

namespace Cslib.Complexity

open BitString Turing.MultiTapeTM

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

open Classical in
/-- The part of an oracle and its extension in `n` variables: the accepted words and, for each
finite field, a polynomial with coefficients fixed by the automorphisms of the field. -/
private structure Block (n : ℕ) where
  words : Set (List Bool)
  poly (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] : MvPolynomial (Fin n) (GaloisField p k)
  poly_mem_restrictDegree (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] :
    poly p k ∈ restrictDegree (Fin n) (GaloisField p k) 2
  eval_poly (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (x : Fin n → Bool) :
    eval (bitPoint x) (poly p k) = bitVal (GaloisField p k) (decide (List.ofFn x ∈ words))
  map_poly (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (g : GaloisField p k ≃+* GaloisField p k) :
    map g.toRingHom (poly p k) = poly p k

/-- The block accepting nothing. -/
private noncomputable def Block.empty (n : ℕ) : Block n where
  words := ∅
  poly _ _ _ _ := 0
  poly_mem_restrictDegree _ _ _ _ := zero_mem _
  eval_poly _ _ _ _ _ := by simp [bitVal]
  map_poly _ _ _ _ _ := map_zero _

/-- The oracle language assembled from blocks. -/
private def oracleSet (b : ∀ n, Block n) : Set (List Bool) := {w | w ∈ (b w.length).words}

/-- The extension oracle assembled from blocks. -/
private noncomputable def extension (b : ∀ n, Block n) : ExtensionOracle (oracleSet b) 2 where
  poly p _ k _ m := (b m).poly p k
  poly_mem_restrictDegree p _ k _ m := (b m).poly_mem_restrictDegree p k
  eval_poly p _ k _ m x := by
    classical
    rw [(b m).eval_poly]
    refine congrArg _ (decide_eq_decide.mpr ?_)
    change _ ↔ List.ofFn x ∈ (b (List.ofFn x).length).words
    rw [List.length_ofFn]

/-- A value of the assembled extension depends only on the block in as many variables as the point
has coordinates. -/
private theorem value_extension {b : ∀ n, Block n} {n : ℕ} {x : Block n} (hb : b n = x)
    (ν : FieldNaming) {c : FiniteFieldCode} {y : List (AdjoinRoot c.f)} (h : y.length = n) :
    (extension b).value ν c y =
      (ν c).symm (eval (fun t => ν c (y.get (t.cast h.symm))) (x.poly c.p c.f.natDegree)) := by
  subst h hb
  rfl

/-- Automorphism invariance of an extension oracle: every polynomial has coefficients fixed by the
automorphisms of its field, making `E.language ν` independent of the naming `ν`. -/
@[expose] def ExtensionOracle.AutInvariant {W : Set (List Bool)} {d : ℕ}
    (E : ExtensionOracle W d) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (m : ℕ)
    (g : GaloisField p k ≃+* GaloisField p k),
    map g.toRingHom (E.poly p k m) = E.poly p k m

/-- An automorphism-invariant extension oracle has the same language under every naming of the
finite fields. -/
theorem ExtensionOracle.language_eq_of_autInvariant {W : Set (List Bool)} {d : ℕ}
    {E : ExtensionOracle W d} (hinv : E.AutInvariant) (ν ν' : FieldNaming) :
    E.language ν = E.language ν' := by
  have hvalue (c : FiniteFieldCode) (y : List (AdjoinRoot c.f)) :
      E.value ν c y = E.value ν' c y := by
    apply (ν' c).injective
    set g : GaloisField c.p c.f.natDegree ≃+* GaloisField c.p c.f.natDegree :=
      (ν c).symm.trans (ν' c) with hg
    have h := map_eval g.toRingHom
      (fun i => ν c (y.get i)) (E.poly c.p c.f.natDegree y.length)
    rw [hinv c.p c.f.natDegree y.length g] at h
    simpa [ExtensionOracle.value, Function.comp_def, hg] using h
  simp only [ExtensionOracle.language, hvalue]

/-- The assembled extension has the same language under all namings. -/
private theorem language_extension_eq (b : ∀ n, Block n) (ν ν' : FieldNaming) :
    (extension b).language ν = (extension b).language ν' :=
  ExtensionOracle.language_eq_of_autInvariant (fun p _ k _ m g => (b m).map_poly p k g) ν ν'

/-- Whether a word is in the language of the assembled extension depends only on the blocks up to
its length. -/
private theorem mem_language_extension_congr {b b' : ∀ n, Block n} (ν : FieldNaming)
    (w : List Bool) (h : ∀ n ≤ w.length, b n = b' n) :
    w ∈ (extension b).language ν ↔ w ∈ (extension b').language ν := by
  refine ExtensionOracle.mem_language_congr fun e he => ?_
  have hlen : e.point.length ≤ w.length := he ▸ e.length_point_le_length
  exact value_extension rfl ν rfl |>.trans (value_extension (h _ hlen).symm ν rfl).symm

/-- Over a finite Galois extension `L` of `K`, if a polynomial `P` of degree at most `d` in each
variable extends a Boolean function `f` on the cube and agrees with an automorphism-invariant
polynomial `P₀` on a set `Y` closed under the automorphisms, then such a polynomial exists with
coefficients fixed by the automorphisms: sum the conjugates of its multiple by an element of trace
one. -/
theorem exists_forall_map_eq_self {σ K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {d : ℕ} {P₀ P : MvPolynomial σ L}
    (hP : P ∈ restrictDegree σ L d) (f : (σ → Bool) → Bool)
    (hf : ∀ x, eval (bitPoint x) P = bitVal L (f x)) (Y : Set (σ → L))
    (hY : ∀ g : Gal(L/K), ∀ y ∈ Y, g ∘ y ∈ Y)
    (hP₀ : ∀ g : Gal(L/K), map (g : L →+* L) P₀ = P₀)
    (hagree : ∀ y ∈ Y, eval y P = eval y P₀) :
    ∃ u ∈ restrictDegree σ L d, (∀ x, eval (bitPoint x) u = bitVal L (f x)) ∧
      (∀ y ∈ Y, eval y u = eval y P₀) ∧ ∀ g : Gal(L/K), map (g : L →+* L) u = u := by
  classical
  obtain ⟨a, ha⟩ := Algebra.trace_surjective K L 1
  have hsum : ∑ g : Gal(L/K), g a = 1 := by
    rw [← trace_eq_sum_automorphisms, ha, map_one]
  -- the value of a conjugate at a point is the conjugate of the value at the conjugate point
  have hconj (g : Gal(L/K)) (y : σ → L) :
      eval y (map (g : L →+* L) (C a * P)) = g (a * eval (g.symm ∘ y) P) := by
    have h := map_eval (g : L →+* L) (g.symm ∘ y) (C a * P)
    rw [show (g : L →+* L) ∘ (g.symm ∘ y) = y from funext fun t => g.apply_symm_apply _,
      map_mul (eval _), eval_C] at h
    exact h.symm
  refine ⟨∑ g : Gal(L/K), map (g : L →+* L) (C a * P), sum_mem fun g _ => ?_, fun x => ?_,
    fun y hy => ?_, fun h => ?_⟩
  · have haP : C a * P ∈ restrictDegree σ L d := by
      rw [C_mul']
      exact Submodule.smul_mem _ _ hP
    rw [mem_restrictDegree] at haP ⊢
    exact fun s hs => haP s (support_map_subset _ _ hs)
  · have hbit (g : Gal(L/K)) : g.symm ∘ bitPoint x = (bitPoint x : σ → L) := by
      funext t
      simp [bitVal, apply_ite g.symm]
    simp_rw [map_sum, hconj, hbit, hf, map_mul]
    simp [bitVal, apply_ite, hsum]
  · simp_rw [map_sum, hconj]
    have hterm (g : Gal(L/K)) : g (a * eval (g.symm ∘ y) P) = g a * eval y P₀ := by
      rw [hagree _ (hY g.symm y hy), map_mul]
      have hm := map_eval (g : L →+* L) (g.symm ∘ y) P₀
      rw [show (g : L →+* L) ∘ (g.symm ∘ y) = y from funext fun t => g.apply_symm_apply _,
        hP₀ g] at hm
      exact congrArg (g a * ·) hm
    simp_rw [hterm, ← Finset.sum_mul, hsum, one_mul]
  · rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    rw [map_map]
    rfl

/-- The order of the field of a query: its characteristic and degree. -/
abbrev ExtensionQuery.fieldOrder (e : ExtensionQuery) : Nat.Primes × ℕ+ :=
  (⟨e.code.p, e.code.prime.out⟩, ⟨e.code.f.natDegree, e.code.irreducible.natDegree_pos⟩)

/-- **The points asked about.** For finitely many words of length at most `ℓ`, there are sets of
points in `n` variables over the fields of the various orders, closed under the automorphisms, of
total size at most `ℓ` times the number of words, which contain the point of every query in `n`
variables among the words. -/
theorem exists_query_points (ν : FieldNaming) (n ℓ : ℕ) (Q : Finset (List Bool))
    (hQ : ∀ v ∈ Q, v.length ≤ ℓ) :
    ∃ Y : ∀ i : Nat.Primes × ℕ+, Finset (Fin n → GaloisField i.1 i.2),
      (∀ s : Finset (Nat.Primes × ℕ+), ∑ i ∈ s, (Y i).card ≤ Q.card * ℓ) ∧
      (∀ (i : Nat.Primes × ℕ+) (g : Gal(GaloisField i.1 i.2 / ZMod i.1))
        (y : Fin n → GaloisField i.1 i.2), y ∈ Y i → (fun t => g (y t)) ∈ Y i) ∧
      ∀ e : ExtensionQuery, encExtensionQuery e ∈ Q → ∀ h : e.point.length = n,
        (fun t => ν e.code (e.point.get (t.cast h.symm))) ∈ Y e.fieldOrder := by
  classical
  have hfin : (encExtensionQuery ⁻¹' (Q : Set (List Bool))).Finite :=
    Q.finite_toSet.preimage encExtensionQuery.injective.injOn
  -- the images of the point of a query under the automorphisms of its field
  let orbit (e : ExtensionQuery) : Finset (Σ i : Nat.Primes × ℕ+, Fin n → GaloisField i.1 i.2) :=
    if h : e.point.length = n then
      Finset.univ.image fun g :
          Gal(GaloisField e.fieldOrder.1 e.fieldOrder.2 / ZMod e.fieldOrder.1) =>
        ⟨e.fieldOrder, fun t => g (ν e.code (e.point.get (t.cast h.symm)))⟩
    else ∅
  let S := hfin.toFinset.biUnion orbit
  refine ⟨fun i => S.preimage
    (Sigma.mk (β := fun i : Nat.Primes × ℕ+ => Fin n → GaloisField i.1 i.2) i)
    sigma_mk_injective.injOn, fun s => ?_, fun i g y hy => ?_, fun e he h => ?_⟩
  · have horbit : ∀ e ∈ hfin.toFinset, (orbit e).card ≤ ℓ := fun e he => by
      simp only [orbit]
      split
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
          GaloisField.finrank _ e.fieldOrder.2.ne_zero]
        exact e.natDegree_le_length.trans (hQ _ (hfin.mem_toFinset.mp he))
      · simp
    have hqueries : hfin.toFinset.card ≤ Q.card := Finset.card_le_card_of_injOn encExtensionQuery
      (fun e he => hfin.mem_toFinset.mp he) encExtensionQuery.injective.injOn
    rw [← Finset.card_sigma]
    calc _ ≤ S.card := Finset.card_le_card fun z hz =>
          Finset.mem_preimage.mp (Finset.mem_sigma.mp hz).2
      _ ≤ hfin.toFinset.card * ℓ := Finset.card_biUnion_le_card_mul _ _ _ horbit
      _ ≤ Q.card * ℓ := Nat.mul_le_mul_right ℓ hqueries
  · obtain ⟨e, he, hy⟩ := Finset.mem_biUnion.mp (Finset.mem_preimage.mp hy)
    refine Finset.mem_preimage.mpr (Finset.mem_biUnion.mpr ⟨e, he, ?_⟩)
    by_cases h : e.point.length = n
    · simp only [orbit, dite_eq_left h, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨g', hg'⟩ := hy
      cases hg'
      exact ⟨g * g', rfl⟩
    · simp [orbit, h] at hy
  · refine Finset.mem_preimage.mpr (Finset.mem_biUnion.mpr ⟨e, hfin.mem_toFinset.mpr he, ?_⟩)
    simp only [orbit, dite_eq_left h]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

/-- **The blocks that keep the answers.** Given finitely many words of length at most `ℓ`, there is
a set `B` of at most `ℓ` times as many points of the cube as there are words, such that for every
Boolean function `f` vanishing on `B`, some block accepts the words of the points where `f` is
`true` and has polynomials vanishing at the point of every query in `n` variables among the
words. -/
private theorem exists_block (ν : FieldNaming) (n ℓ : ℕ) (Q : Finset (List Bool))
    (hQ : ∀ v ∈ Q, v.length ≤ ℓ) :
    ∃ B : Finset (Fin n → Bool), B.card ≤ Q.card * ℓ ∧ ∀ f : (Fin n → Bool) → Bool,
      (∀ z ∈ B, f z = false) → ∃ x : Block n, x.words = List.ofFn '' {z | f z = true} ∧
        ∀ e : ExtensionQuery, encExtensionQuery e ∈ Q → ∀ h : e.point.length = n,
          eval (fun t => ν e.code (e.point.get (t.cast h.symm)))
            (x.poly e.code.p e.code.f.natDegree) = 0 := by
  classical
  obtain ⟨Y, hY, hclosed, hmem⟩ := exists_query_points ν n ℓ Q hQ
  -- Lemma 4.5, starting from the zero polynomials, which extend the zero function
  obtain ⟨B, hB, h45⟩ := exists_card_le_forall_exists_mem_restrictDegree_two
    (F := fun i : Nat.Primes × ℕ+ => GaloisField i.1 i.2) (fun _ : Fin n → Bool => false)
    (fun _ => 0) (fun _ => zero_mem _) (fun _ _ => by simp [bitVal]) Y _ hY
  refine ⟨B, hB, fun f hf => ?_⟩
  obtain ⟨P, hP⟩ := h45 f hf
  choose u hdeg hcube hvanish hfix using fun i => exists_forall_map_eq_self
    (K := ZMod i.1) (P₀ := 0) (hP i).1 _ (hP i).2.1 (Y i) (hclosed i)
    (fun _ => map_zero _) (hP i).2.2
  refine ⟨{
      words := List.ofFn '' {z | f z = true}
      poly := fun p _ k _ => u (⟨p, Fact.out⟩, ⟨k, NeZero.pos k⟩)
      poly_mem_restrictDegree := fun p _ k _ => hdeg (⟨p, Fact.out⟩, ⟨k, NeZero.pos k⟩)
      eval_poly := fun p _ k _ x =>
        (hcube (⟨p, Fact.out⟩, ⟨k, NeZero.pos k⟩) x).trans <| congrArg (bitVal _) <| by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, List.ofFn_injective.mem_set_image,
            Set.mem_ofPred_eq]
      map_poly := fun p _ k _ g => hfix (⟨p, Fact.out⟩, ⟨k, NeZero.pos k⟩)
        (AlgEquiv.ofCommutes (R := ZMod p) (A₁ := GaloisField p k) (A₂ := GaloisField p k)
          (e := g) fun a => RingHom.congr_fun
            (Subsingleton.elim (g.toRingHom.comp (algebraMap _ _)) (algebraMap _ _)) a) },
    rfl, fun e he h => (hvanish e.fieldOrder _ (hmem e he h)).trans (map_zero _)⟩

/-- **The choices against a candidate.** If the block at `n` is empty, there is a set `B` of at most
as many points of the cube as the square of the clock, such that every Boolean function vanishing on
`B` can be put at `n` without changing the answers to the candidate's requests. -/
private theorem exists_block_agreeing (ν : FieldNaming) (candidate : ClockedOracleMachine) (n : ℕ)
    (b : ∀ n, Block n) (hb : b n = Block.empty n) :
    ∃ B : Finset (Fin n → Bool), B.card ≤ candidate.clock n * candidate.clock n ∧
      ∀ f : (Fin n → Bool) → Bool, (∀ z ∈ B, f z = false) →
        ∃ x : Block n, x.words = List.ofFn '' {z | f z = true} ∧
          ∀ q ∈ OracleComp.queriesWith (languageOracle ((extension b).language ν))
              (candidate.run (List.replicate n true)),
            q.2 ∈ (extension (Function.update b n x)).language ν ↔
              q.2 ∈ (extension b).language ν := by
  classical
  set Q := OracleComp.queriesWith (languageOracle ((extension b).language ν))
    (candidate.run (List.replicate n true)) with hQ
  have hcard : (Q.map Prod.snd).toFinset.card ≤ candidate.clock n :=
    (List.toFinset_card_le _).trans <| by
      rw [List.length_map]
      simpa using candidate.length_queriesWith_run_le (List.replicate n true) _
  obtain ⟨B, hB, h⟩ := exists_block ν n (candidate.clock n) (Q.map Prod.snd).toFinset
    fun v hv => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      simpa using candidate.length_le_of_mem_queriesWith_run (List.replicate n true) _ q hq
  refine ⟨B, hB.trans (Nat.mul_le_mul_right _ hcard), fun f hf => ?_⟩
  obtain ⟨x, hx, hzero⟩ := h f hf
  refine ⟨x, hx, fun q hq => ExtensionOracle.mem_language_congr fun e he => ?_⟩
  by_cases h : e.point.length = n
  · rw [value_extension (Function.update_self ..) ν h, value_extension hb ν h,
      hzero e (List.mem_toFinset.mpr (he ▸ List.mem_map_of_mem hq)) h]
    simp [Block.empty]
  · exact (value_extension (Function.update_of_ne h x b) ν rfl).trans
      (value_extension rfl ν rfl).symm

open Classical in
/-- A block in `n` variables is half dense when it accepts either no word of length `n` or at least
half of the `2 ^ n` words of that length. -/
private def Block.HalfDense {n : ℕ} (x : Block n) : Prop :=
  (∃ w ∈ x.words, w.length = n) →
    2 ^ n ≤ 2 * (Finset.univ.filter fun z : Fin n → Bool => List.ofFn z ∈ x.words).card

/-- **The diagonalization.** Some oracle and extension assembled from half-dense blocks have the
unary length language of the oracle outside `P` relative to the extension, under every naming of the
finite fields. -/
private theorem exists_halfDense_blocks_notMem_PWithOracle :
    ∃ b : ∀ n, Block n, (∀ n, (b n).HalfDense) ∧ ∀ ν : FieldNaming,
      unaryLengthLanguage (oracleSet b) ∉ PWithOracle ((extension b).language ν) encBits := by
  classical
  obtain ⟨ν₀⟩ : Nonempty FieldNaming := inferInstance
  obtain ⟨b, hb⟩ := exists_oracle_diagonal_of_blocks
    (Block := fun n => {x : Block n // x.HalfDense})
    (fun n => ⟨Block.empty n, fun ⟨_, hw, _⟩ => hw.elim⟩)
    (fun b => (extension fun m => (b m).val).language ν₀)
    (fun _ _ w h => mem_language_extension_congr ν₀ w fun n hn => congrArg Subtype.val (h n hn))
    (fun (c : ClockedOracleMachine) n => c.accept (List.replicate n true))
    (fun n x => ∃ w ∈ x.val.words, w.length = n) fun c =>
      (PolynomiallyBounded.eventually_lt_two_pow (f := fun n => 2 * (c.clock n * c.clock n))
        (by fun_prop)).mono fun n hn b hbn => by
        by_cases hacc : OracleComp.interpret (m := Id)
            (languageOracle ((extension fun m => (b m).val).language ν₀))
            (c.accept (List.replicate n true)) = true
        · -- an accepting run is wrong when the block stays empty
          refine ⟨b n, fun q _ => by rw [Function.update_eq_self], ?_⟩
          simp [hacc, hbn, Block.empty]
        obtain ⟨B, hB, h⟩ := exists_block_agreeing ν₀ c n (fun m => (b m).val)
          (congrArg Subtype.val hbn)
        -- `B` has fewer than half of the points of the cube: accept all the others
        have hB2 : 2 * B.card < 2 ^ n := (Nat.mul_le_mul_left 2 hB).trans_lt hn
        obtain ⟨x, hx, hq⟩ := h (fun z => decide (z ∉ B)) fun z hz => by simp [hz]
        obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Finset.univ)
          (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega)
        have hdense : x.HalfDense := fun _ => by
          have hcompl :
              (Finset.univ.filter fun z : Fin n → Bool => List.ofFn z ∈ x.words) = Bᶜ := by
            ext z
            rw [Finset.mem_filter, hx, List.ofFn_injective.mem_set_image, Finset.mem_compl]
            simp
          rw [hcompl, Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          omega
        refine ⟨⟨x, hdense⟩, fun q hmem => ?_, fun hiff =>
          hacc (hiff.2 ⟨List.ofFn w, hx ▸ ⟨w, decide_eq_true hw, rfl⟩, List.length_ofFn⟩)⟩
        have hupdate : (fun m => (Function.update b n ⟨x, hdense⟩ m).val) =
            Function.update (fun m => (b m).val) n x :=
          funext (Function.apply_update (fun _ => Subtype.val) b n _)
        rw [hupdate]
        exact hq q (by simpa only [ClockedOracleMachine.queriesWith_accept] using hmem)
  refine ⟨fun m => (b m).val, fun n => (b n).property, fun ν hPmem => ?_⟩
  rw [language_extension_eq _ ν ν₀] at hPmem
  obtain ⟨f, hf, hdecides⟩ := hPmem
  obtain ⟨c, hc⟩ := ClockedOracleMachine.exists_interpret_accept_eq hf
  obtain ⟨n, hn⟩ := hb c
  apply hn
  have hcn := hc (List.replicate n true)
  simp only [encBits_apply] at hcn
  rw [hcn]
  have hwords : (∃ w ∈ oracleSet fun m => (b m).val, w.length = n) ↔
      ∃ w ∈ (b n).val.words, w.length = n :=
    exists_congr fun w => and_congr_left fun h => h ▸ Iff.rfl
  rw [← hwords, ← replicate_mem_unaryLengthLanguage, hdecides]

/-- **Aaronson–Wigderson, Theorem 5.3, with its separating language** [AaronsonWigderson2009]:
there are an oracle language `A` and an extension oracle `E` of `A`, of degree at most two in each
variable, such that under every naming of the finite fields the unary length language of `A` is not
decidable in polynomial time relative to the language of `E`. -/
theorem exists_unaryLengthLanguage_notMem_PWithOracle_extension :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
      ∀ ν : FieldNaming, unaryLengthLanguage A ∉ PWithOracle (E.language ν) encBits := by
  obtain ⟨b, -, hb⟩ := exists_halfDense_blocks_notMem_PWithOracle
  exact ⟨oracleSet b, extension b, hb⟩

/-- **Aaronson–Wigderson, Theorem 5.3** [AaronsonWigderson2009]: there are an oracle language `A`
and an extension oracle `E` of `A`, of degree at most two in each variable, such that under every
naming of the finite fields `NP` relative to `A` is not contained in `P` relative to the language
of `E`. So the inclusion `NP ⊆ P` does not algebrize. -/
theorem exists_not_NPWithOracle_subset_PWithOracle_extension :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
      ∀ ν : FieldNaming, ¬NPWithOracle A encBits ⊆ PWithOracle (E.language ν) encBits := by
  obtain ⟨A, E, h⟩ := exists_unaryLengthLanguage_notMem_PWithOracle_extension
  exact ⟨A, E, fun ν hsub => h ν (hsub (unaryLengthLanguage_mem_NPWithOracle A))⟩

/-- **The separating language, with whole values** [AaronsonWigderson2009]: there are an oracle
language `A` and an extension oracle `E` of `A`, of degree at most two in each variable, such that
under every naming of the finite fields the unary length language of `A` is not decided in
polynomial time even when each request receives the whole value of the extension at a point
(`Cslib.Complexity.ExtensionOracle.valueOracle`). -/
theorem exists_unaryLengthLanguage_notMem_PWithFunctionOracle_valueOracle :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
      ∀ ν : FieldNaming, unaryLengthLanguage A ∉ PWithFunctionOracle (E.valueOracle ν) encBits := by
  obtain ⟨A, E, h⟩ := exists_unaryLengthLanguage_notMem_PWithOracle_extension
  exact ⟨A, E, fun ν hP => h ν (E.PWithFunctionOracle_valueOracle_subset ν encBits hP)⟩

/-- **Aaronson–Wigderson, Theorem 5.3, with whole values** [AaronsonWigderson2009]: there are an
oracle language `A` and an extension oracle `E` of `A`, of degree at most two in each variable,
such that under every naming of the finite fields `NP` relative to `A` is not contained in
polynomial time with the whole values of the extension. -/
theorem exists_not_NPWithOracle_subset_PWithFunctionOracle_valueOracle :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
      ∀ ν : FieldNaming,
        ¬NPWithOracle A encBits ⊆ PWithFunctionOracle (E.valueOracle ν) encBits := by
  obtain ⟨A, E, h⟩ := exists_unaryLengthLanguage_notMem_PWithFunctionOracle_valueOracle
  exact ⟨A, E, fun ν hsub => h ν (hsub (unaryLengthLanguage_mem_NPWithOracle A))⟩

open Classical in
/-- If at every length where `B` has a word at least half of all words are in `B`, then the unary
length language of `B` is in `RP` relative to `B`: ask about a random word. -/
private theorem unaryLengthLanguage_mem_RPWithOracle {B : Set (List Bool)}
    (h : ∀ n, (∃ w ∈ B, w.length = n) →
      2 ^ n ≤ 2 * (Finset.univ.filter fun z : Fin n → Bool => List.ofFn z ∈ B).card) :
    unaryLengthLanguage B ∈ RPWithOracle B encBits := by
  refine ⟨Polynomial.X, _, computableInPolyTimeWithOracle_all_and_mem B, fun x => ?_⟩
  have hlen : Polynomial.X.eval (encBits x).length = x.length := by simp
  rw [hlen]
  refine ⟨fun ⟨hall, hw⟩ => ?_, fun hx r => ?_⟩
  · refine (h _ hw).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun z hz => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, List.all_eq_true,
      id, decide_eq_true_eq] at hz ⊢
    exact ⟨hall, hz⟩
  · refine Bool.eq_false_iff.mpr fun hacc => hx ?_
    simp only [Bool.and_eq_true, List.all_eq_true, id, decide_eq_true_eq] at hacc
    exact ⟨hacc.1, _, hacc.2, List.length_ofFn⟩

/-- **Aaronson–Wigderson, the remark after Theorem 5.3** [AaronsonWigderson2009]: there are an
oracle language `A` and an extension oracle `E` of `A`, of degree at most two in each variable, such
that under every naming of the finite fields `RP` relative to `A` is not contained in `P` relative
to the language of `E`. So the inclusion `RP ⊆ P` does not algebrize. The separation also holds when
each request receives the whole value at a point, since polynomial time with whole values is
contained in `P` relative to the language
(`Cslib.Complexity.ExtensionOracle.PWithFunctionOracle_valueOracle_subset`). -/
theorem exists_not_RPWithOracle_subset_PWithOracle_extension :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
      ∀ ν : FieldNaming, ¬RPWithOracle A encBits ⊆ PWithOracle (E.language ν) encBits := by
  classical
  obtain ⟨b, hhalf, hb⟩ := exists_halfDense_blocks_notMem_PWithOracle
  refine ⟨oracleSet b, extension b, fun ν hsub => hb ν (hsub
    (unaryLengthLanguage_mem_RPWithOracle fun n ⟨w, hw, hn⟩ => ?_))⟩
  have hword (v : List Bool) (hv : v.length = n) : v ∈ oracleSet b ↔ v ∈ (b n).words :=
    hv ▸ Iff.rfl
  simp only [hword _ List.length_ofFn]
  exact hhalf n ⟨w, (hword w hn).1 hw, hn⟩

end Cslib.Complexity
