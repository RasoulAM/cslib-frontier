/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Equivocation
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Random ciphers

A **random cipher** in Hellman's sense ([Hellman1977], §II, p. 290), his bijective variant of
Shannon's, deciphers under each key by a uniformly random permutation of the `|M|` messages,
independently from key to key. So it is a family `E : K → Equiv.Perm M` drawn uniformly.
Theorem 1 of [Hellman1977] says that, for a uniform key and a message uniform on a set `L` of
meaningful messages, such a cipher expects `(|K| - 1) |L| / |M|` spurious keys on average over the
ensemble: each of the `|K| - 1` wrong keys deciphers the cryptogram into a meaningful message with
probability `|L| / |M|`.

Hellman's Theorem 2 (`EncScheme.le_expectedSpuriousKeyCount`) bounds every cipher below by
`|K| |L| / |M| - 1`, which is the ensemble average minus `1 - |L| / |M|`. Together the two
theorems give, for ciphers whose keys permute the messages, the Theorem 2 half of Hellman's claim
that random ciphers are essentially the worst possible (p. 292, where he draws it from Theorems 2
and 3).

## Main results

* `EncScheme.expectedSpuriousKeyCount_eq_sum`: the expected number of spurious keys, as an average
  over keys and meaningful messages.
* `EncScheme.spuriousKeyCount_eq_sum`: for injective encryption, the spurious keys of `enc k₀ m₀`
  are counted by the pairs of a key `k ≠ k₀` and a message `m ∈ L` with `enc k m = enc k₀ m₀`.
* `EncScheme.sum_expectedSpuriousKeyCount_perm`: Hellman's Theorem 1, the ensemble average.
* `EncScheme.exists_expectedSpuriousKeyCount_perm_le`: some cipher does as well as the average.

## References

* [M. E. Hellman, *An Extension of the Shannon Theory Approach to Cryptography*][Hellman1977],
  §II, Theorem 1, eqs. (6)–(10), p. 291.
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy

open Cslib.Probability.PMF

universe u

variable {K M : Type u}

namespace EncScheme

section Spurious

variable {C : Type u} [Fintype K] (enc : K → M → C) (L : Finset M)

/-- **Spurious keys, pair by pair**: when each key enciphers injectively and `m₀ ∈ L`, the spurious
keys of the cryptogram `enc k₀ m₀` are counted by the pairs of a key `k ≠ k₀` and a meaningful
message `m ∈ L` with `enc k m = enc k₀ m₀`. -/
theorem spuriousKeyCount_eq_sum [DecidableEq K] [DecidableEq C]
    (hinj : ∀ k, Function.Injective (enc k)) {k₀ : K} {m₀ : M} (hm₀ : m₀ ∈ L) :
    (spuriousKeyCount enc L (enc k₀ m₀) : ℝ) =
      ∑ k ∈ Finset.univ.erase k₀, ∑ m ∈ L, if enc k m = enc k₀ m₀ then (1 : ℝ) else 0 := by
  have hk₀ : k₀ ∈ consistentKeys enc L (enc k₀ m₀) :=
    (mem_consistentKeys _ _ _ _).2 ⟨m₀, hm₀, rfl⟩
  have hset : (consistentKeys enc L (enc k₀ m₀)).erase k₀ =
      (Finset.univ.erase k₀).filter (· ∈ consistentKeys enc L (enc k₀ m₀)) := by
    ext k
    simp [and_comm]
  rw [spuriousKeyCount_eq, ← Finset.card_erase_of_mem hk₀, hset, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_boole]
  split_ifs with hk
  · obtain ⟨m, hm, hme⟩ := (mem_consistentKeys _ _ _ _).1 hk
    have hone : L.filter (fun m' => enc k m' = enc k₀ m₀) = {m} := by
      ext m'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, he⟩ => hinj k (he.trans hme.symm), fun he => he ▸ ⟨hm, hme⟩⟩
    simp [hone]
  · have hnone : L.filter (fun m' => enc k m' = enc k₀ m₀) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun m hm he => hk ((mem_consistentKeys _ _ _ _).2 ⟨m, hm, he⟩)
    simp [hnone]

variable [Nonempty K] [Fintype C] (dec : K → C → M) (h : ∀ k, Function.LeftInverse (dec k) (enc k))
  (hL : L.Nonempty)

/-- **The expected number of spurious keys, key by key**: for a uniform key and a message uniform on
`L`, it is the average over keys `k₀` and messages `m₀ ∈ L` of the spurious keys of `enc k₀ m₀`. -/
theorem expectedSpuriousKeyCount_eq_sum :
    expectedSpuriousKeyCount enc L dec h hL =
      (∑ k₀, ∑ m₀ ∈ L, (spuriousKeyCount enc L (enc k₀ m₀) : ℝ)) /
        (Fintype.card K * L.card) := by
  classical
  have : Finite M := Finite.of_injective _ (h (Classical.arbitrary K)).injective
  have := Fintype.ofFinite M
  have hlaw : (ofPure (uniformOfFintype K) enc dec h).marginalCiphertextDist
      (uniformOfFinset L hL) = (uniformOfFinset L hL).bind fun m =>
        (uniformOfFintype K).map (enc · m) := rfl
  unfold expectedSpuriousKeyCount
  rw [hlaw, sum_bind_mul]
  simp only [sum_map_mul, sum_uniformOfFintype_toReal_mul_eq_div, uniformOfFinset_apply_toReal,
    ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun m₀ _ => ?_
  field_simp

end Spurious

section Random

variable [Fintype K] [Nonempty K] [DecidableEq K] [Fintype M] [DecidableEq M]

/-- **Hellman's Theorem 1** [Hellman, Theorem 1, eqs. (6)–(10), p. 291][Hellman1977]: over the
ensemble of random ciphers, the families `E` of permutations of `M` indexed by `K` with each family
equally likely, the expected number of spurious keys for a uniform key and a message uniform on `L`
averages to `(|K| - 1) |L| / |M|`. In Hellman's notation, with `|K| = 2^H(K)`, `|L| = 2^(RN)` and
`|M| = 2^(R₀N)`, this is `n̄ₖ = (2^H(K) - 1) 2^(-ND)` for `D = R₀ - R`. Each wrong key `k`
deciphers the cryptogram into one of the `|L|` meaningful messages for a share `|L| / |M|` of the
families (`Cslib.ForMathlib.Equiv.Perm.card_filter_pi_apply_eq_apply_mul`). -/
theorem sum_expectedSpuriousKeyCount_perm (L : Finset M) (hL : L.Nonempty) :
    ∑ E : K → Equiv.Perm M, expectedSpuriousKeyCount (fun k => ⇑(E k)) L
        (fun k => ⇑(E k).symm) (fun k => (E k).left_inv) hL =
      Fintype.card (K → Equiv.Perm M) * ((Fintype.card K - 1) * L.card / Fintype.card M) := by
  calc _ = ∑ E : K → Equiv.Perm M, (∑ k₀, ∑ m₀ ∈ L, ∑ k ∈ Finset.univ.erase k₀, ∑ m ∈ L,
          if E k m = E k₀ m₀ then (1 : ℝ) else 0) / (Fintype.card K * L.card) := by
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [expectedSpuriousKeyCount_eq_sum]
        congr 1
        refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun m₀ hm₀ => ?_
        exact spuriousKeyCount_eq_sum (fun k => ⇑(E k)) L (fun k => (E k).injective) hm₀
    _ = (∑ k₀, ∑ m₀ ∈ L, ∑ k ∈ Finset.univ.erase k₀, ∑ m ∈ L, ∑ E : K → Equiv.Perm M,
          if E k m = E k₀ m₀ then (1 : ℝ) else 0) / (Fintype.card K * L.card) := by
        rw [← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
    _ = (∑ _k₀ : K, ∑ _m₀ ∈ L, ∑ _k ∈ Finset.univ.erase _k₀, ∑ _m ∈ L,
          (Fintype.card (K → Equiv.Perm M) / Fintype.card M : ℝ)) /
            (Fintype.card K * L.card) := by
        congr 1
        refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun m₀ _ =>
          Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m _ => ?_
        have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos_iff.2 ⟨m⟩
        rw [Finset.sum_boole, eq_div_iff hM.ne']
        exact_mod_cast
          Cslib.ForMathlib.Equiv.Perm.card_filter_pi_apply_eq_apply_mul
            (Finset.ne_of_mem_erase hk) m m₀
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        field_simp

omit [DecidableEq K] [DecidableEq M] in
/-- **Some cipher does as well as the random cipher**, by averaging Hellman's Theorem 1
(`sum_expectedSpuriousKeyCount_perm`): there is a
family of permutations whose cipher expects at most `(|K| - 1) |L| / |M|` spurious keys. -/
theorem exists_expectedSpuriousKeyCount_perm_le (L : Finset M) (hL : L.Nonempty) :
    ∃ E : K → Equiv.Perm M, expectedSpuriousKeyCount (fun k => ⇑(E k)) L
        (fun k => ⇑(E k).symm) (fun k => (E k).left_inv) hL ≤
      (Fintype.card K - 1) * L.card / Fintype.card M := by
  classical
  obtain ⟨E, -, hE⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
    (g := fun _ => ((Fintype.card K : ℝ) - 1) * L.card / Fintype.card M)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (sum_expectedSpuriousKeyCount_perm L hL).le)
  exact ⟨E, hE⟩

end Random

end EncScheme

end Cslib.Crypto.Protocols.PerfectSecrecy
