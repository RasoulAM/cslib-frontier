/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltFresh

/-!
# Salt-Freshness `BF-ROM` and `AI-ROM` Lifting Steps for Salted Linkable Ring Signatures

These theorems fall short of standalone LRS unforgeability or signer-anonymity security: every
theorem below is a **salt-freshness lifting step** that instantiates
`CslibFrontier.Crypto.Models.AIROM.SaltFresh` for the unforgeability and signer-anonymity
experiments of the salted linkable ring signature, and lifts the resulting `(P, T)`-`BF-ROM` bounds
to `(S, T)`-`AI-ROM` bounds through the bit-fixing presampling theorems of
`CslibFrontier.Crypto.Models.AIROM.Core`.

Every bound assumes a *salt-fresh* premise (`SaltFreshSearchBound` or `SaltFreshDistBound`) on the
same LRS game for the same online adversary `A.online σ`: no LRS reduction to a distinct hardness or
extraction experiment is proved, and LRS unforgeability and signer-anonymity reductions remain open.
In particular, because `AIROMAdversary` is computationally unbounded, an explicit 1-query anonymity
adversary can recover `sk 0` by discrete logarithm and query `(a, .inl (spec.tagImg (ring 0)))`
once to test `σ.keyImage ≠ sk 0 • spec.toPt v`, breaking `SaltFreshDistBound` with advantage
`1 - O(1 / |G|)`; a true LRS anonymity proof requires a computational assumption on the group.
With no advice (`S = 0`) the lifting steps collapse to the plain random-oracle premise, with no
presampling or salt terms.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedLrsForge_le_of_saltFresh_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedLrsAnon_le_of_saltFresh_le`: `(P, T)`-`BF-ROM` salt-freshness
  lifting steps `P / |Salt| + eps`.
* `Cslib.Crypto.AIROM.airom_saltedLrsForge_le_of_saltFresh_le`,
  `Cslib.Crypto.AIROM.airom_saltedLrsForge_le_two_of_saltFresh_le`: `(S, T)`-`AI-ROM`
  salt-freshness lifting steps for the unforgeability experiment in multiplicative search form and
  its factor-`2` specialization `2 * (P / |Salt| + eps) + 2 ^ (-slack)` when
  `(S + slack) * T_exp <= P`.
* `Cslib.Crypto.AIROM.airom_saltedLrsAnon_le_of_saltFresh_le`: `(S, T)`-`AI-ROM` salt-freshness
  lifting step for the anonymity experiment in additive distinguishing form.
* `Cslib.Crypto.AIROM.airom_saltedLrsForge_le_of_advice_eq_zero_of_rom_le`,
  `Cslib.Crypto.AIROM.airom_saltedLrsAnon_le_of_advice_eq_zero_of_rom_le`: `S = 0` lifting steps
  in terms of the plain random-oracle premise alone.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K G R Tg M State : Type} {n : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Tg] [DecidableEq Tg]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]

omit [Nonempty Salt] in
/-- The salt-fresh premise at budget `0` is the plain random-oracle premise. -/
private theorem saltFreshSearchBound_zero {body : Salt → SaltedLRSComp Salt Tg M G R n Bool}
    {ε : ℝ}
    (h : ∀ a : Salt, Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R)
      (body a)] ≤ ε) :
    SaltFreshSearchBound 0 body ε := fun O a _ => by
  rw [O.toPMF_of_fixed_eq_empty (Finset.card_eq_zero.mp (Nat.le_zero.mp O.card_le))]
  exact h a

omit [Nonempty Salt] in
/-- The salt-fresh distinguishing premise at budget `0` is the plain random-oracle premise. -/
private theorem saltFreshDistBound_zero {body₀ body₁ : Salt → SaltedLRSComp Salt Tg M G R n Bool}
    {ε : ℝ}
    (h : ∀ a : Salt,
      |Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R) (body₀ a)] -
        Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R) (body₁ a)]| ≤ ε) :
    SaltFreshDistBound 0 body₀ body₁ ε := fun O a _ => by
  rw [O.toPMF_of_fixed_eq_empty (Finset.card_eq_zero.mp (Nat.le_zero.mp O.card_le))]
  exact h a

variable [NeZero n] [Ring K] [AddCommGroup G] [Module K G] [Fintype K] [Nonempty K]

/-! ### Unforgeability -/

section Forge

variable [DecidableEq K]

/-- Salt-freshness lifting step (not a standalone unforgeability bound): after
`bfrom_salted_search_le`, bounds the `BF-ROM` forging probability by `P / |Salt| + eps` assuming
the salt-fresh forging probability of the same game and adversary is at most `eps`. No LRS
reduction is proved; LRS unforgeability reductions remain open. -/
public theorem bfrom_saltedLrsForge_le_of_saltFresh_le {P q : ℕ}
    (O : BitFixingOracle (SaltedLRSDomain Salt Tg M G n) R P) (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (B : SaltedLRSOnline Salt Tg M K G R State n) {ε : ℝ}
    (hfresh : SaltFreshSearchBound P (saltedLrsForgeBody spec keyGen q B) ε) :
    (Game.succProbability (bfromGame O (saltedLrsForgeExperiment spec keyGen q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  rw [Game.coe_succProbability]
  exact bfrom_salted_search_le O (saltedLrsForgeBody spec keyGen q B) hfresh

/-- Salt-freshness lifting step (not a standalone unforgeability bound): after
`bfrom_saltedLrsForge_le_of_saltFresh_le`, lifts the `BF-ROM` premise to the `AI-ROM` in
multiplicative search form for every `1 <= P` and `0 < slack`, with total experiment query count
`T_exp = (q + 1) * T + (4 * q + 2) * n`. No LRS reduction is proved; LRS unforgeability reductions
remain open. -/
public theorem airom_saltedLrsForge_le_of_saltFresh_le {S q T P : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (A : SaltedLRSForgeAdversary Salt Tg M K G R State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hfresh : ∀ σ : BitString S,
      SaltFreshSearchBound P (saltedLrsForgeBody spec keyGen q (A.online σ)) ε) :
    (Game.succProbability (saltedLrsForgeGame spec keyGen q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) *
          (((q + 1) * T + (4 * q + 2) * n : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) + ε) + (2 : ℝ) ^ (-slack) := by
  rw [Game.coe_succProbability]
  refine airom_to_bfrom_search_of_le (saltedLrsForgeExperiment spec keyGen q)
    (fun _ hB => isQueryBounded_saltedLrsForgeExperiment spec keyGen hB) A hA hP hslack
    fun O σ => ?_
  rw [← Game.coe_succProbability]
  exact bfrom_saltedLrsForge_le_of_saltFresh_le O spec keyGen (A.online σ) (hfresh σ)

/-- Salt-freshness lifting step (not a standalone unforgeability bound): factor-`2` specialization
of `airom_saltedLrsForge_le_of_saltFresh_le` when `(S + slack) * T_exp <= P`, giving
`2 * (P / |Salt| + eps) + 2 ^ (-slack)` from the assumed salt-fresh premise on the same game and
adversary. LRS unforgeability reductions remain open. -/
public theorem airom_saltedLrsForge_le_two_of_saltFresh_le {S q T P : ℕ}
    (spec : SaltedLRSSpec K G R Tg) (keyGen : ProbComp (Fin n → K))
    (A : SaltedLRSForgeAdversary Salt Tg M K G R State n S)
    (hA : A.IsQueryBounded T) {slack ε : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * T + (4 * q + 2) * n : ℕ) : ℝ) ≤ (P : ℝ))
    (hfresh : ∀ σ : BitString S,
      SaltFreshSearchBound P (saltedLrsForgeBody spec keyGen q (A.online σ)) ε) :
    (Game.succProbability (saltedLrsForgeGame spec keyGen q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ε) + (2 : ℝ) ^ (-slack) := by
  rw [Game.coe_succProbability]
  refine airom_to_bfrom_search_two_of_le (saltedLrsForgeExperiment spec keyGen q)
    (fun _ hB => isQueryBounded_saltedLrsForgeExperiment spec keyGen hB) A hA hslack hregime
    fun O σ => ?_
  rw [← Game.coe_succProbability]
  exact bfrom_saltedLrsForge_le_of_saltFresh_le O spec keyGen (A.online σ) (hfresh σ)

/-- Salt-freshness lifting step without advice (not a standalone unforgeability bound): for
`S = 0`, `bfrom_saltedLrsForge_le_of_saltFresh_le` collapses to the assumed plain random-oracle
forging bound `eps` on the same game and adversary, with no salt or presampling terms. LRS
unforgeability reductions remain open. -/
public theorem airom_saltedLrsForge_le_of_advice_eq_zero_of_rom_le {S q : ℕ}
    (spec : SaltedLRSSpec K G R Tg) (keyGen : ProbComp (Fin n → K))
    (A : SaltedLRSForgeAdversary Salt Tg M K G R State n S) {ε : ℝ} (hS : S = 0)
    (hROM : ∀ (σ : BitString S) (a : Salt),
      Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R)
        (saltedLrsForgeBody spec keyGen q (A.online σ) a)] ≤ ε) :
    (Game.succProbability (saltedLrsForgeGame spec keyGen q A) : ℝ) ≤ ε := by
  subst hS
  let v : SaltedLRSDomain Salt Tg M G n → R := fun _ => Classical.arbitrary R
  have h := bfrom_saltedLrsForge_le_of_saltFresh_le (⟨∅, le_rfl, v⟩ : BitFixingOracle _ R 0) spec
    keyGen (A.online fun _ => false) (saltFreshSearchBound_zero (hROM fun _ => false))
  rw [Nat.cast_zero, zero_div, zero_add] at h
  rwa [saltedLrsForgeGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v fun _ => false]

end Forge

/-! ### Signer Anonymity -/

section Anon

/-- Salt-freshness lifting step (not a standalone anonymity bound): after `bfrom_salted_dist_le`,
bounds the `BF-ROM` anonymity advantage by `P / |Salt| + eps` assuming the salt-fresh advantage of
the same game and adversary is at most `eps`. Because `AIROMAdversary` is computationally
unbounded, an explicit 1-query adversary can recover `sk 0` by discrete logarithm and query
`(a, .inl (spec.tagImg (ring 0)))` to break `SaltFreshDistBound` with advantage `1 - O(1 / |G|)`.
LRS anonymity reductions remain open. -/
public theorem bfrom_saltedLrsAnon_le_of_saltFresh_le {P : ℕ}
    (O : BitFixingOracle (SaltedLRSDomain Salt Tg M G n) R P) (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (B : SaltedLRSAnonOnline Salt Tg M K G R State n) {ε : ℝ}
    (hfresh : SaltFreshDistBound P (saltedLrsAnonBody spec keyGen false B)
      (saltedLrsAnonBody spec keyGen true B) ε) :
    (Game.advantage (bfromGame O (saltedLrsAnonExperiment spec keyGen false) B)
      (bfromGame O (saltedLrsAnonExperiment spec keyGen true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε :=
  bfrom_salted_dist_le O _ _ hfresh

/-- Salt-freshness lifting step (not a standalone anonymity bound): after
`bfrom_saltedLrsAnon_le_of_saltFresh_le`, lifts the `BF-ROM` premise to the `AI-ROM` for every
`1 <= P` and `0 < slack`, with total experiment query count `T_exp = 2 * T + 4 * n`. Because
`AIROMAdversary` is computationally unbounded, a 1-query adversary can recover `sk 0` by discrete
logarithm and break `SaltFreshDistBound` with advantage `1 - O(1 / |G|)`. LRS anonymity reductions
remain open. -/
public theorem airom_saltedLrsAnon_le_of_saltFresh_le {S T P : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (A : SaltedLRSAnonAdversary Salt Tg M K G R State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hfresh : ∀ σ : BitString S, SaltFreshDistBound P (saltedLrsAnonBody spec keyGen false
      (A.online σ)) (saltedLrsAnonBody spec keyGen true (A.online σ)) ε) :
    (Game.advantage (saltedLrsAnonGame spec keyGen false A)
      (saltedLrsAnonGame spec keyGen true A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 4 * n : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedLrsAnonExperiment spec keyGen false)
    (saltedLrsAnonExperiment spec keyGen true)
    (fun _ hB => isQueryBounded_saltedLrsAnonExperiment spec keyGen false hB)
    (fun _ hB => isQueryBounded_saltedLrsAnonExperiment spec keyGen true hB) A hA hP hslack
    fun O σ => bfrom_saltedLrsAnon_le_of_saltFresh_le O spec keyGen (A.online σ) (hfresh σ)

/-- Salt-freshness lifting step without advice (not a standalone anonymity bound): for `S = 0`,
`bfrom_saltedLrsAnon_le_of_saltFresh_le` collapses to the assumed plain random-oracle anonymity
bound `eps` on the same game and adversary. Because `AIROMAdversary` is computationally unbounded,
a 1-query adversary can recover `sk 0` by discrete logarithm and break the plain random-oracle
advantage with advantage `1 - O(1 / |G|)`. LRS anonymity reductions remain open. -/
public theorem airom_saltedLrsAnon_le_of_advice_eq_zero_of_rom_le {S : ℕ}
    (spec : SaltedLRSSpec K G R Tg) (keyGen : ProbComp (Fin n → K))
    (A : SaltedLRSAnonAdversary Salt Tg M K G R State n S)
    {ε : ℝ} (hS : S = 0)
    (hROM : ∀ (σ : BitString S) (a : Salt),
      |Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R)
          (saltedLrsAnonBody spec keyGen false (A.online σ) a)] -
        Pr[evalAgainstOracle (uniformOracle (SaltedLRSDomain Salt Tg M G n) R)
          (saltedLrsAnonBody spec keyGen true (A.online σ) a)]| ≤ ε) :
    (Game.advantage (saltedLrsAnonGame spec keyGen false A)
      (saltedLrsAnonGame spec keyGen true A) : ℝ) ≤ ε := by
  subst hS
  let v : SaltedLRSDomain Salt Tg M G n → R := fun _ => Classical.arbitrary R
  have h := bfrom_saltedLrsAnon_le_of_saltFresh_le (⟨∅, le_rfl, v⟩ : BitFixingOracle _ R 0) spec
    keyGen (A.online fun _ => false) (saltFreshDistBound_zero (hROM fun _ => false))
  rw [Nat.cast_zero, zero_div, zero_add] at h
  rwa [saltedLrsAnonGame, saltedLrsAnonGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v fun _ => false,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v fun _ => false]

end Anon

end Cslib.Crypto.AIROM
