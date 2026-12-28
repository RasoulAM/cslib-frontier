/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.PCLinear

/-!
# Collected results: subdirect decomposition for polynomially complete and prime linear WNU algebras
-/

register_result "idem-alg-pc-linear-decomp" where
  title := "Subdirect decomposition for finite products of polynomially complete and prime linear \
    WNU algebras"
  topic := "structural complexity"
  original := true
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 2.2 Theorem 2.11 (Absorption Theorem) and Section 4 Theorem 4.1 \
        (Cyclic Term Theorem; background algebraic foundations)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 2.2 (pp. 8–12) and Section 4 \
        (pp. 19–25)" },
    { paper := BartoKrokhinWillard2017,
      theorem := "Section 4.4 Definition 39 and Theorem 41 (Taylor and WNU terms; background \
        survey context)",
      locator := "Dagstuhl Follow-Ups 7, 2017, Section 4.4 (pp. 17–18)" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.isPrimeLinearWNU_subalg_affine_and_prime_split,
    Cslib.Logic.Polymorphism.IdemAlg.subdirect_pc_primeLinear_decomp
  ]
  review := .recorded
  scope := "Independent formulation (original := true, citing verified BartoKozik2012 absorption \
    and cyclic-term foundations and BartoKrokhinWillard2017 survey context as background; D. Zhuk, \
    A Proof of the CSP Dichotomy Conjecture, J. ACM 67(5) Art. 30 2020 / arXiv:1704.01914v11 was \
    not directly inspected in full text, so no Zhuk bibliography key or section/theorem/page \
    locator is claimed). \
    Covers: (1) isPrimeLinearWNU_subalg_affine_and_prime_split — for arbitrary products of \
    wnuSig m (2 ≤ m) algebras transported to ZMod (p i) with prime p i via coordinatewise sum (no \
    finiteness hypothesis on the index type; since 2 ≤ m, every p i divides m - 1 ≠ 0 so only \
    finitely many distinct primes occur), gives p i ∣ m - 1, affine-Maltsev closure t - u + v, \
    and prime-block splitting of subalgebras; and \
    (2) subdirect_pc_primeLinear_decomp — for finite products of finite wnuSig m algebras that are \
    either polynomially complete, binary-absorption-free, central-free, and Taylor, or prime \
    linear WNU, characterizes subdirect subalgebras by pairwise PC projections (each full or the \
    graph of an algebra isomorphism) decoupled from the full projection on prime linear \
    coordinates (including empty index, subsingleton carrier, and empty carrier boundaries). \
    Does not cover critical relations, binary-absorption/central reductions, or the CSP algorithm."
