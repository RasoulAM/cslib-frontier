/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.BurnsideBrauer -- shake: keep
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.DihedralQuaternionSeparation
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.FrobeniusDivisibility
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.FrobeniusMackey
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.FrobeniusSchur
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurFirst
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurSecond

/-!
# Schur Orthogonality, Frobenius Reciprocity, Mackey Theory, Frobenius-Schur, and Brauer

Umbrella re-export module for strictly zero-`Real` and zero-`Complex` representation theory of
finite groups built directly on Mathlib's `Representation`, `Representation.character`,
`Representation.IntertwiningMap`, `Representation.Equiv`, `Representation.IsIrreducible`,
`Representation.invariants`, `Representation.coindV` / `Representation.coind`, `ConjClasses`,
`LinearMap.IsSymm` / `LinearMap.IsAlt`, and `DihedralGroup 4` / `QuaternionGroup 2`.

## Main results

* `Cslib.RepresentationTheory.CharactersAndMackey.schur_matrix_coeff_and_first_orthogonality`,
  `Cslib.RepresentationTheory.CharactersAndMackey.exists_completeIrrepSystem`,
  `Cslib.RepresentationTheory.CharactersAndMackey.isIrreducible_iff`,
  `Cslib.RepresentationTheory.CharactersAndMackey.isIrreducible_of_equiv`,
  `Cslib.RepresentationTheory.CharactersAndMackey.intertwinerCongrEquiv`,
  `Cslib.RepresentationTheory.CharactersAndMackey.equivProdOfIsCompl`: Schur's (1905)
  matrix-coefficient and first character orthogonality relations (`[IsAlgClosed K]` and
  `(Fintype.card G : K) ≠ 0`), existence of complete irrep systems (`(Fintype.card G : K) ≠ 0`),
  and arbitrary-characteristic representation helpers (in `SchurMackeyBrauer.SchurFirst`).
* `Cslib.RepresentationTheory.CharactersAndMackey.schur_second_orthogonality_and_class_functions`,
  `CharactersAndMackey.nonempty_equiv_iff_character_eq_and_isIrreducible_iff`: `∑ d_i ^ 2 = |G|`,
  `r = Nat.card (ConjClasses G)`, column orthogonality, and class-function Fourier expansion
  (`[IsAlgClosed K]`, `(Fintype.card G : K) ≠ 0`), together with characteristic-zero character
  determination (`[CharZero K]`, `[IsAlgClosed K]`) (in `SchurMackeyBrauer.SchurSecond`).
* `Cslib.RepresentationTheory.CharactersAndMackey.coind_finrank_and_character`,
  `Cslib.RepresentationTheory.CharactersAndMackey.frobenius_reciprocity_spec_and_charInner`,
  `Cslib.RepresentationTheory.CharactersAndMackey.mackey_double_coset_decomposition`,
  `Cslib.RepresentationTheory.CharactersAndMackey.mackey_irreducibility_iff`:
  arbitrary-characteristic coinduced dimension, left/right Frobenius reciprocity equivalences and
  evaluation laws, and Mackey's double-coset decomposition; induced character formula when
  `(Fintype.card H : K) ≠ 0`; `charInner` adjunction when `(Fintype.card G : K) ≠ 0`; and Mackey's
  irreducibility criterion when `[IsAlgClosed K]` and `(Fintype.card G : K) ≠ 0`
  (in `SchurMackeyBrauer.FrobeniusMackey`).
* `Cslib.RepresentationTheory.CharactersAndMackey.card_rootsOfUnityFinset`,
  `Cslib.RepresentationTheory.CharactersAndMackey.finite_order_spectral_decomp`,
  `Cslib.RepresentationTheory.CharactersAndMackey.frobenius_irred_finrank_dvd_card`: root-of-unity
  counting, finite-order spectral decomposition, central character integrality, and Frobenius's
  (1896) divisibility `Module.finrank K V ∣ Fintype.card G` over `[CharZero K]` and
  `[IsAlgClosed K]` (in `SchurMackeyBrauer.FrobeniusDivisibility`).
* `Cslib.RepresentationTheory.CharactersAndMackey.frobenius_schur_indicator_and_involution_count`:
  Frobenius-Schur (1906) bilinear-form classification (`[IsAlgClosed K]`,
  `(Fintype.card G : K) ≠ 0`, and `(2 : K) ≠ 0`) and involution count (`[IsAlgClosed K]` and
  `(Fintype.card G : K) ≠ 0`, including `char K = 2` for odd `|G|`)
  (in `SchurMackeyBrauer.FrobeniusSchur`).
* `Cslib.RepresentationTheory.CharactersAndMackey.dihedral8_vs_quat8_frobenius_schur_separation`:
  separation of `DihedralGroup 4` and `QuaternionGroup 2` by the Frobenius-Schur indicator despite
  identical character tables, over `[IsAlgClosed K]` with `(2 : K) ≠ 0` (equivalently
  `(Fintype.card G : K) ≠ 0` since `|G| = 8`) (in
  `SchurMackeyBrauer.DihedralQuaternionSeparation`).
* `Cslib.RepresentationTheory.CharactersAndMackey.burnside_brauer_faithful_tensor_power`:
  Burnside-Brauer (1911/1964) faithful tensor-power theorem via cyclotomic Galois conjugates and
  Ramanujan sums, over `[CharZero K]` and `[IsAlgClosed K]`
  (in `SchurMackeyBrauer.BurnsideBrauer`).

## Implementation notes

* Every submodule maintains `assert_not_exists Real` and `assert_not_exists Complex`, keeping all
  proofs purely algebraic. The verified characteristic hypotheses vary by theorem:
  - **Arbitrary characteristic (including modular `char K ∣ |G|`):** `isIrreducible_iff`,
    `isIrreducible_of_equiv`, `intertwinerCongrEquiv`, `equivProdOfIsCompl`, `character_prod`,
    `character_pi`, `tensorPowRep_zero_succ_and_character`, `mem_rootsOfUnityFinset`,
    `frobeniusReciprocityLeft`, `frobeniusReciprocityRight`, the dimension conjunct of
    `coind_finrank_and_character`, the left/right evaluation conjuncts of
    `frobenius_reciprocity_spec_and_charInner`, and `mackey_double_coset_decomposition`.
  - **Coprime subgroup/group order (`(Fintype.card H : K) ≠ 0` or `(Fintype.card G : K) ≠ 0`):**
    the induced-character conjunct of `coind_finrank_and_character` (`(Fintype.card H : K) ≠ 0`);
    the `charInner` adjunction conjunct of `frobenius_reciprocity_spec_and_charInner`,
    `maschke_exists_invariant_compl`, `exists_fin_irred_decomposition`, and
    `exists_completeIrrepSystem` (`(Fintype.card G : K) ≠ 0`); and, with `[IsAlgClosed K]` and
    `(Fintype.card G : K) ≠ 0`, `schur_matrix_coeff_and_first_orthogonality`,
    `exists_mult_decomp_in_system`, `schur_second_orthogonality_and_class_functions`,
    `mackey_irreducibility_iff`, and the involution-count conjunct of
    `frobenius_schur_indicator_and_involution_count`.
  - **Coprime characteristic different from `2` (`[IsAlgClosed K]`, `(Fintype.card G : K) ≠ 0`,
    `(2 : K) ≠ 0`):** the bilinear-form classification conjunct of
    `frobenius_schur_indicator_and_involution_count`, and
    `dihedral8_vs_quat8_frobenius_schur_separation` (where `|D_8| = |Q_8| = 8 = 2 ^ 3`).
  - **Characteristic `0` (`[CharZero K]`, `[IsAlgClosed K]`):**
    `nonempty_equiv_iff_character_eq_and_isIrreducible_iff`, `card_rootsOfUnityFinset`,
    `finite_order_spectral_decomp`, `frobenius_irred_finrank_dvd_card`, and
    `burnside_brauer_faithful_tensor_power`.

## References

* G. Frobenius, *Über Gruppencharaktere*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1896)
* G. Frobenius, *Über Relationen zwischen den Charakteren einer Gruppe und denen ihrer
  Untergruppen*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1898)
* I. Schur, *Neue Begründung der Theorie der Gruppencharaktere*, Sitzungsber. Preuss. Akad.
  Wiss. Berlin (1905)
* G. Frobenius, I. Schur, *Über die reellen Darstellungen der endlichen Gruppen*, Sitzungsber.
  Preuss. Akad. Wiss. Berlin (1906)
* W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge Univ. Press (1911)
* G. W. Mackey, *On induced representations of groups*, Amer. J. Math. 73 (1951)
* R. Brauer, *A note on theorems of Burnside and Blichfeldt*, Proc. Amer. Math. Soc. 15 (1964)
-/

public section

assert_not_exists Real
assert_not_exists Complex
