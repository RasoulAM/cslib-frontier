/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Equivocation
public import CslibFrontier.Probability.PoissonBinomial
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Random ciphers

A **random cipher** in Hellman's sense ([Hellman1977], §II, p. 290), his bijective variant of
Shannon's, deciphers under each key by a uniformly random permutation of the `|M|` messages,
independently from key to key. So it is a family `E : K → Equiv.Perm M` drawn uniformly.
Theorem 1 of [Hellman1977] says that, for a uniform key and a message uniform on a set `L` of
meaningful messages, such a cipher expects `(|K| - 1) |L| / |M|` spurious keys on average over the
ensemble: each of the `|K| - 1` wrong keys deciphers the cryptogram into a meaningful message with
probability `|L| / |M|`. Corollary 1 sharpens this to the whole law; in the form proved here, for
a fixed key and meaningful message, the number of spurious keys is binomial with `|K| - 1` trials
and success probability `|L| / |M|`, because the wrong keys' permutations are independent of the
true key's, which fixes the cryptogram.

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
* `EncScheme.map_spuriousKeyCount_perm_eq_poissonBinomial`: Hellman's Corollary 1, the binomial law
  of the number of spurious keys.

## References

* [M. E. Hellman, *An Extension of the Shannon Theory Approach to Cryptography*][Hellman1977],
  §II, Theorem 1, eqs. (6)–(10), and Corollary 1, p. 291.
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

section Binomial

open Finset
open scoped Nat ENNReal unitInterval

variable [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]

omit [Fintype M] in
/-- For a cipher whose keys permute the messages, the spurious keys of `E k₀ m₀` with `m₀ ∈ L` are
the other keys `k` whose permutation takes the cryptogram back into `L`. -/
private theorem spuriousKeyCount_perm_eq_card (L : Finset M) (E : K → Equiv.Perm M) (k₀ : K)
    {m₀ : M} (hm₀ : m₀ ∈ L) :
    spuriousKeyCount (fun k => ⇑(E k)) L (E k₀ m₀) =
      #{k ∈ univ.erase k₀ | (E k).symm (E k₀ m₀) ∈ L} := by
  have h := spuriousKeyCount_eq_sum (fun k => ⇑(E k)) L (fun k => (E k).injective) (k₀ := k₀) hm₀
  rw [← Nat.cast_inj (R := ℝ), h, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [← Equiv.eq_symm_apply, sum_ite_eq', Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

/-- A uniformly random permutation takes a fixed message `c` back into `L` with probability
`|L| / |M|`. -/
private theorem map_uniformOfFintype_perm_symm_mem (L : Finset M) (c : M) {q : I}
    (hq : (q : ℝ) = L.card / Fintype.card M) :
    (uniformOfFintype (Equiv.Perm M)).map (fun τ => decide (τ.symm c ∈ L)) = coin q := by
  have hM : 0 < Fintype.card M := Fintype.card_pos_iff.2 ⟨c⟩
  have hcount : #{τ : Equiv.Perm M | τ.symm c ∈ L} = L.card * (Fintype.card M - 1)! := by
    rw [card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm M => τ.symm c)
      (s := {τ : Equiv.Perm M | τ.symm c ∈ L}) (t := L) fun τ hτ => (mem_filter.1 hτ).2]
    rw [sum_const_nat fun m hm => ?_]
    rw [← Equiv.Perm.card_filter_apply_eq m c]
    congr 1
    ext τ
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_eq]
    exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ by simpa using hm, h.symm⟩⟩
  refine ext_bool ?_
  rw [uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_subtype, coin_apply,
    ite_eq_left rfl, hq, Fintype.card_perm, ← Nat.mul_factorial_pred hM.ne']
  simp only [decide_eq_true_eq, hcount, Nat.cast_mul]
  rw [ENNReal.mul_div_mul_right _ _ (by exact_mod_cast (Nat.factorial_pos _).ne')
    (ENNReal.natCast_ne_top _), ENNReal.ofReal_div_of_pos (by exact_mod_cast hM),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- **Hellman's Corollary 1** [Hellman, Corollary 1, p. 291][Hellman1977]: over the ensemble of
random ciphers (the families `E` of permutations of `M` indexed by `K`, each equally likely), the
number of spurious keys of the cryptogram of a fixed meaningful message `m₀ ∈ L` under a fixed key
`k₀` has the binomial law with `n = |K| - 1` trials and success probability `p = |L| / |M|`.
`E` gives the encipherments, where Hellman's Definition draws the decipherments; inverting each
permutation preserves the uniform law on families, so the ensembles agree. Hellman conditions on
the intercepted cryptogram; here the true key and message are fixed instead,
and the true key's permutation fixes the cryptogram. In Hellman's notation `n = 2^H(K) - 1` and
`p = 2^(-ND)`, which are these values when the key is uniform, `|L| = 2^(RN)` and
`|M| = 2^(R₀N)`. Each wrong key `k` gives a spurious key when
its independent, uniform permutation takes the cryptogram back into `L`. -/
theorem map_spuriousKeyCount_perm_eq_poissonBinomial (L : Finset M) (k₀ : K) {m₀ : M}
    (hm₀ : m₀ ∈ L) :
    (uniformOfFintype (K → Equiv.Perm M)).map
        (fun E : K → Equiv.Perm M => spuriousKeyCount (fun k => ⇑(E k)) L (E k₀ m₀)) =
      poissonBinomial (List.replicate (Fintype.card K - 1)
        (⟨L.card / Fintype.card M, by positivity, div_le_one_of_le₀
          (by exact_mod_cast L.card_le_univ) (by positivity)⟩ : I)) := by
  set q : I := ⟨L.card / Fintype.card M, by positivity, div_le_one_of_le₀
    (by exact_mod_cast L.card_le_univ) (by positivity)⟩
  -- the wrong keys, listed as `Fin (|K| - 1)`
  have hs : Fintype.card {k // k ≠ k₀} = Fintype.card K - 1 := by
    rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
  let e : Fin (Fintype.card K - 1) ↪ K :=
    (Fintype.equivFinOfCardEq hs).symm.toEmbedding.trans (Function.Embedding.subtype _)
  -- for each cryptogram `c`, the wrong keys taking `c` into `L` are binomially many
  have hlaw : ∀ c : M, (uniformOfFintype (K → Equiv.Perm M)).map
      (fun E => #{k ∈ univ.erase k₀ | (E k).symm c ∈ L}) =
        poissonBinomial (List.replicate (Fintype.card K - 1) q) := fun c => by
    have hcount : ∀ E : K → Equiv.Perm M, #{k ∈ univ.erase k₀ | (E k).symm c ∈ L} =
        ∑ i, if decide ((E (e i)).symm c ∈ L) then 1 else 0 := fun E => by
      rw [card_filter, sum_subtype (univ.erase k₀) (p := fun k => k ≠ k₀)
        fun k => by simp only [mem_erase, mem_univ, and_true]]
      exact (Fintype.sum_equiv (Fintype.equivFinOfCardEq hs) _ _ fun k => by
        simp only [e, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Function.Embedding.coe_subtype, Equiv.symm_apply_apply, decide_eq_true_eq])
    simp only [hcount]
    rw [← map_pi_count_eq_poissonBinomial_replicate _ _
      (map_uniformOfFintype_perm_symm_mem L c rfl), pi_uniformOfFintype,
      ← uniformOfFintype_pi_map_comp_embedding e, PMF.map_comp]
    rfl
  -- condition on the key `k₀`'s permutation, which fixes the cryptogram
  have hupd : ∀ (τ : Equiv.Perm M) (E : K → Equiv.Perm M),
      spuriousKeyCount (fun k => ⇑(Function.update E k₀ τ k)) L (Function.update E k₀ τ k₀ m₀) =
        #{k ∈ univ.erase k₀ | (E k).symm (τ m₀) ∈ L} := fun τ E => by
    rw [spuriousKeyCount_perm_eq_card L _ k₀ hm₀, Function.update_self]
    refine congrArg card (filter_congr fun k hk => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  calc _ = (uniformOfFintype (Equiv.Perm M)).bind fun τ =>
        (uniformOfFintype (K → Equiv.Perm M)).map
          (fun E => #{k ∈ univ.erase k₀ | (E k).symm (τ m₀) ∈ L}) := by
        rw [← PMF.bind_pure_comp, bind_uniformOfFintype_update k₀]
        refine congrArg _ (funext fun τ => ?_)
        rw [← PMF.bind_pure_comp]
        simp only [Function.comp_def, hupd]
    _ = _ := by simp only [hlaw, PMF.bind_const]

end Binomial

end EncScheme

end Cslib.Crypto.Protocols.PerfectSecrecy
