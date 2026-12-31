/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.PublicCoin
public import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID.Block
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Public-coin (AM) interaction-tree value and AM lifting

For any public-coin round specification `s : RoundSpec`, challenge samplers
`smp : PerVerifier PMF s`, and terminal transcript payoff `f : Transcript s → ℝ`, the exact optimal
prover value is defined by structural recursion on `s` (`treeValue`): maximizing over prover
messages at `.prover M` turns and averaging over public challenges at `.verifier Q` turns. When
`Transcript s` is finite and nonempty, `treeValue` equals the supremum of `V.acceptProb p P` over
all randomized adaptive prover strategies `P : ProverStrategy s` (`treeValue_eq_sSup_acceptProb`),
is attained by a deterministic greedy argmax prover
(`exists_proverStrategy_expectPayoff_eq_treeValue`), and is `1`-Lipschitz in the supremum norm on
`Transcript s → ℝ` (`abs_treeValue_sub_le`).

Using `treeValue`, Chiesa and Gur's `r`-round AM lifting theorem
[Chiesa and Gur, Theorem 5 and Section 5.2][ChiesaGur2018] converts any public-coin AM distribution
tester with communication complexity at most `c` bits (`HasCommBound s c`) and `s` samples into a
proof-free distribution tester using `O((c + 1) * s)` samples (`amLiftedTester`,
`isTester_amLiftedTester`, `am_lifting_to_tester`): the induced tester draws `m = 18 * (c + 3)`
independent blocks of `V.samples` samples, estimates every transcript's post-interaction acceptance
probability via `Cslib.Probability.PMF.empiricalFrequency {true}` on those shared blocks, evaluates
`treeValue` on the empirical payoffs, and thresholds at `(c_prob + s_prob) / 2`. Two-sided
Hoeffding concentration (`PMF.iid_bool_count_far_le`) and a union bound over all
`|Transcript s| ≤ 2 ^ c` transcripts show that all empirical payoffs simultaneously lie within
`(c_prob - s_prob) / 2`, so `1`-Lipschitz stability preserves both completeness and soundness.

Note that the ITCS 2018 conference version states Theorem 5 informally for constant proximity (the
full ECCC TR17-155 version was not consulted locally), while the Lean theorem establishes an
explicit quantitative sample bound for every `ε`.

## Main definitions

* `Cslib.DistributionTesting.Interactive.treeValue`: exact recursive interaction-tree value
  (supremum over prover turns, expectation over verifier turns).
* `Cslib.DistributionTesting.Interactive.amLiftedTester`: proof-free distribution tester induced
  from a public-coin AM verifier by evaluating `treeValue` on empirical transcript acceptance
  frequencies.

## Main results

* `Cslib.DistributionTesting.Interactive.expectPayoff_le_treeValue`,
  `Cslib.DistributionTesting.Interactive.exists_proverStrategy_expectPayoff_eq_treeValue`,
  `Cslib.DistributionTesting.Interactive.treeValue_eq_sSup_acceptProb`: exact characterization of
  the optimal AM acceptance probability via `treeValue`, attained by a deterministic greedy prover.
* `Cslib.DistributionTesting.Interactive.abs_treeValue_sub_le`: `1`-Lipschitz stability of
  `treeValue` under uniform perturbations of terminal payoffs.
* `Cslib.DistributionTesting.Interactive.isTester_amLiftedTester`: general-gap AM-to-BPP lifting
  for arbitrary `s_prob < c_prob` and block count `m`.
* `Cslib.DistributionTesting.Interactive.am_lifting_to_tester`: Chiesa-Gur Theorem 5, lifting any
  `c`-bit, `s`-sample public-coin AM distribution tester to a proof-free `18 * (c + 3) * s`-sample
  `IsTester`.

## References

* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14, Theorem 5 (p. 53:5) and Section 5.2 (pp. 53:9-53:10)][ChiesaGur2018].
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963].

Reuses `CslibFrontier.Probability.IID.Block` (authors: Christian Reitwiessner, Samuel Schlesinger),
`CslibFrontier.Probability.PMF.Event` (authors: Josha Dekker, Devon Tuma, Kexing Ying,
Samuel Schlesinger, Renfei Zhou), `CslibFrontier.Probability.PMF.Expect` and
`CslibFrontier.Probability.PMF.Union` (authors: Samuel Schlesinger, Renfei Zhou), and
`CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.PublicCoin`,
`CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`,
`CslibFrontier.Probability.Concentration`, `CslibFrontier.Probability.PMF.RealExpect`,
`CslibFrontier.Probability.PMF.ToReal`, and `CslibFrontier.Probability.Product.Estimator`
(author: Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability.PMF

universe u

variable {α : Type u}

/-! ### Exact interaction-tree value -/

/-- Exact optimal prover value of a public-coin interaction tree with round specification `s`,
verifier challenge samplers `smp`, and terminal transcript payoff `f`: takes the supremum over
prover messages at `.prover` turns and the expectation over challenges at `.verifier` turns. -/
noncomputable def treeValue :
    (s : RoundSpec) → PerVerifier PMF s → (Transcript s → ℝ) → ℝ
  | [], _, f => f ()
  | .prover M :: s, smp, f =>
      ⨆ m : M, treeValue s smp (fun τ => f (m, τ))
  | .verifier Q :: s, (μ, smp), f =>
      ∑' q : Q, (μ q).toReal * treeValue s smp (fun τ => f (q, τ))

/-- `treeValue` on an empty protocol returns `f ()`. -/
@[simp, scoped grind =] theorem treeValue_nil (smp : PerVerifier PMF []) (f : Transcript [] → ℝ) :
    treeValue [] smp f = f () := by rw [treeValue]

/-- `treeValue` unfolding on a prover turn. -/
@[simp, scoped grind =] theorem treeValue_cons_prover (M : Type) (s : RoundSpec)
    (smp : PerVerifier PMF s) (f : Transcript (.prover M :: s) → ℝ) :
    treeValue (.prover M :: s) smp f = ⨆ m : M, treeValue s smp (fun τ => f (m, τ)) := by
  rw [treeValue]

/-- `treeValue` unfolding on a verifier turn. -/
@[simp, scoped grind =] theorem treeValue_cons_verifier (Q : Type) (s : RoundSpec)
    (μ : PMF Q) (smp : PerVerifier PMF s) (f : Transcript (.verifier Q :: s) → ℝ) :
    treeValue (.verifier Q :: s) (μ, smp) f =
      ∑' q : Q, (μ q).toReal * treeValue s smp (fun τ => f (q, τ)) := by
  rw [treeValue]

/-- Helper splitting `Finite` and `Nonempty` of `Transcript (t :: s)` into its head message type and
tail transcript type. -/
private theorem finite_nonempty_cons {t : Turn} {s : RoundSpec}
    (hfin : Finite (Transcript (t :: s))) (hne : Nonempty (Transcript (t :: s))) :
    Finite t.Message ∧ Nonempty t.Message ∧ Finite (Transcript s) ∧ Nonempty (Transcript s) := by
  obtain ⟨⟨m₀, τ₀⟩⟩ := hne
  exact ⟨Finite.of_injective (·, τ₀) fun _ _ h => (Prod.mk.inj h).1, ⟨m₀⟩,
    Finite.of_injective (m₀, ·) fun _ _ h => (Prod.mk.inj h).2, ⟨τ₀⟩⟩

/-- Tower law for real expectations of `p.bind K` when the codomain `β` is finite (allowing an
arbitrary, possibly uncountable, index type `ι`). -/
private theorem sum_bind_toReal_mul {ι β : Type*} [Fintype β] (p : PMF ι) (K : ι → PMF β)
    (f : β → ℝ) :
    ∑ b : β, ((p.bind K) b).toReal * f b =
      ∑' i : ι, (p i).toReal * ∑ b : β, (K i b).toReal * f b := by
  have hsum (b : β) : Summable fun i : ι => (p i).toReal * ((K i b).toReal * f b) :=
    summable_toReal_mul_of_abs_le p (fun i => (K i b).toReal * f b) (C := |f b|) fun i _ => by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) (toReal_apply_le_one (K i) b)
  calc ∑ b : β, ((p.bind K) b).toReal * f b
      = ∑ b : β, ∑' i : ι, (p i).toReal * ((K i b).toReal * f b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [bind_apply_toReal_tsum, ← tsum_mul_right]
        exact tsum_congr fun i => mul_assoc _ _ _
    _ = ∑' i : ι, ∑ b : β, (p i).toReal * ((K i b).toReal * f b) :=
        (Summable.tsum_finsetSum fun b _ => hsum b).symm
    _ = ∑' i : ι, (p i).toReal * ∑ b : β, (K i b).toReal * f b :=
        tsum_congr fun i => (Finset.mul_sum _ _ _).symm

/-- Every `f` on a finite `Transcript s` has a uniform absolute bound on its expected payoffs under
arbitrary `PMF (Transcript s)`. -/
private theorem abs_sum_toReal_mul_le_max {β : Type*} [Fintype β] [Nonempty β] (f : β → ℝ) :
    ∃ C : ℝ, ∀ μ : PMF β, |∑ b : β, (μ b).toReal * f b| ≤ C := by
  obtain ⟨b₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun b => |f b|) Finset.univ_nonempty
  exact ⟨|f b₀|, fun μ => abs_sum_toReal_mul_le_of_support μ fun b _ => hmax b (Finset.mem_univ b)⟩

/-- **Upper bound of `treeValue`**: on a finite transcript space, no randomized adaptive prover
strategy achieves expected terminal payoff exceeding `treeValue s smp f`. -/
theorem expectPayoff_le_treeValue (s : RoundSpec) [hfin : Finite (Transcript s)]
    (smp : PerVerifier PMF s) (P : ProverStrategy s) (f : Transcript s → ℝ) :
    (∑' τ : Transcript s, (runPublicCoin s smp P τ).toReal * f τ) ≤ treeValue s smp f := by
  revert hfin
  induction s with
  | nil =>
    intro _
    simp [tsum_fintype]
  | cons t s ih =>
    intro hfin
    have hne : Nonempty (Transcript (t :: s)) := by
      obtain ⟨τ, -⟩ := (runPublicCoin (t :: s) smp P).support_nonempty
      exact ⟨τ⟩
    obtain ⟨hfinM, hneM, hfinS, hneS⟩ := finite_nonempty_cons hfin hne
    let : Fintype t.Message := Fintype.ofFinite t.Message
    let : Fintype (Transcript s) := Fintype.ofFinite (Transcript s)
    cases t with
    | prover M =>
      rw [runPublicCoin_cons_prover, treeValue_cons_prover, tsum_fintype, sum_bind_toReal_mul]
      obtain ⟨C, hC⟩ := abs_sum_toReal_mul_le_max f
      refine tsum_toReal_mul_le_of_support P
        (summable_toReal_mul_of_abs_le P _ (C := C) fun ⟨m, P'⟩ _ => hC _) fun ⟨m, P'⟩ _ => ?_
      rw [sum_map_mul]
      have hih := ih smp P' (fun τ => f (m, τ))
      rw [tsum_fintype] at hih
      exact hih.trans
        (le_ciSup (f := fun m' : M => treeValue s smp (fun τ => f (m', τ)))
          (Set.Finite.bddAbove (Set.finite_range _)) m)
    | verifier Q =>
      rcases smp with ⟨μ, smp'⟩
      rw [runPublicCoin_cons_verifier, treeValue_cons_verifier, tsum_fintype, tsum_fintype,
        sum_bind_toReal_mul, tsum_fintype]
      refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [sum_bind_toReal_mul]
      obtain ⟨C, hC⟩ := abs_sum_toReal_mul_le_max f
      refine tsum_toReal_mul_le_of_support (P q)
        (summable_toReal_mul_of_abs_le (P q) _ (C := C) fun P' _ => hC _) fun P' _ => ?_
      rw [sum_map_mul]
      have hih := ih smp' P' (fun τ => f (q, τ))
      rwa [tsum_fintype] at hih

/-- **Attainment by a deterministic greedy prover**: on a finite nonempty transcript space, there
exists a prover strategy achieving expected terminal payoff identically equal to `treeValue`. -/
theorem exists_proverStrategy_expectPayoff_eq_treeValue (s : RoundSpec)
    [hfin : Finite (Transcript s)] [hne : Nonempty (Transcript s)]
    (smp : PerVerifier PMF s) (f : Transcript s → ℝ) :
    ∃ P : ProverStrategy s,
      (∑' τ : Transcript s, (runPublicCoin s smp P τ).toReal * f τ) = treeValue s smp f := by
  revert hfin hne
  induction s with
  | nil =>
    intro _ _
    exact ⟨(), by simp [tsum_fintype]⟩
  | cons t s ih =>
    intro hfin hne
    obtain ⟨hfinM, hneM, hfinS, hneS⟩ := finite_nonempty_cons hfin hne
    let : Fintype t.Message := Fintype.ofFinite t.Message
    let : Fintype (Transcript s) := Fintype.ofFinite (Transcript s)
    cases t with
    | prover M =>
      obtain ⟨m₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
        (fun m : M => treeValue s smp (fun τ => f (m, τ))) Finset.univ_nonempty
      obtain ⟨P', hP'⟩ := ih smp (fun τ => f (m₀, τ))
      refine ⟨PMF.pure (m₀, P'), ?_⟩
      rw [runPublicCoin_cons_prover, PMF.pure_bind, treeValue_cons_prover,
        tsum_map_toReal_mul _ (Set.toFinite _) (m₀, ·) f, hP']
      exact le_antisymm
        (le_ciSup (f := fun m : M => treeValue s smp (fun τ => f (m, τ)))
          (Set.Finite.bddAbove (Set.finite_range _)) m₀)
        (ciSup_le fun m => hmax m (Finset.mem_univ m))
    | verifier Q =>
      rcases smp with ⟨μ, smp'⟩
      choose P_q hP_q using fun q : Q => ih smp' (fun τ => f (q, τ))
      refine ⟨fun q => PMF.pure (P_q q), ?_⟩
      rw [runPublicCoin_cons_verifier, treeValue_cons_verifier, tsum_fintype, tsum_fintype,
        sum_bind_toReal_mul, tsum_fintype]
      refine Finset.sum_congr rfl fun q _ => congrArg ((μ q).toReal * ·) ?_
      rw [PMF.pure_bind, sum_map_mul]
      have hq := hP_q q
      rwa [tsum_fintype] at hq

/-- **Exact characterization of optimal AM acceptance probability**: for any public-coin AM
verifier on a finite nonempty transcript space, `treeValue` of the post-interaction acceptance
probabilities equals the supremum of `V.acceptProb p P` over all prover strategies. -/
theorem treeValue_eq_sSup_acceptProb {s : RoundSpec} [Finite (Transcript s)]
    [Nonempty (Transcript s)] (V : DistAMVerifier α s) (p : PMF α) :
    treeValue s V.samplers (fun τ => Cslib.DistributionTesting.acceptProb (V.decide τ) p) =
      sSup (Set.range fun P : ProverStrategy s => V.acceptProb p P) := by
  let f : Transcript s → ℝ := fun τ => Cslib.DistributionTesting.acceptProb (V.decide τ) p
  obtain ⟨P₀, hP₀⟩ := exists_proverStrategy_expectPayoff_eq_treeValue s V.samplers f
  have hP₀' : V.acceptProb p P₀ = treeValue s V.samplers f := by
    rw [V.acceptProb_eq_expect_decide, hP₀]
  have hbdd : BddAbove (Set.range fun P : ProverStrategy s => V.acceptProb p P) :=
    ⟨treeValue s V.samplers f, by
      rintro _ ⟨P, rfl⟩
      dsimp only
      rw [V.acceptProb_eq_expect_decide]
      exact expectPayoff_le_treeValue s V.samplers P f⟩
  refine le_antisymm ?_ ?_
  · rw [← hP₀']
    exact le_csSup hbdd ⟨P₀, rfl⟩
  · refine csSup_le ⟨V.acceptProb p P₀, P₀, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    dsimp only
    rw [V.acceptProb_eq_expect_decide]
    exact expectPayoff_le_treeValue s V.samplers P f

/-- **`1`-Lipschitz stability of `treeValue`**: if two terminal payoff functions differ pointwise by
at most `δ` on a finite nonempty transcript space, their interaction-tree values differ by at most
`δ`. -/
theorem abs_treeValue_sub_le (s : RoundSpec) [hfin : Finite (Transcript s)]
    [hne : Nonempty (Transcript s)] (smp : PerVerifier PMF s) (f g : Transcript s → ℝ) {δ : ℝ}
    (hfg : ∀ τ, |f τ - g τ| ≤ δ) :
    |treeValue s smp f - treeValue s smp g| ≤ δ := by
  revert hfin hne
  induction s with
  | nil =>
    intro _ _
    simpa only [treeValue_nil] using hfg ()
  | cons t s ih =>
    intro hfin hne
    obtain ⟨hfinM, hneM, hfinS, hneS⟩ := finite_nonempty_cons hfin hne
    let : Fintype t.Message := Fintype.ofFinite t.Message
    let : Fintype (Transcript s) := Fintype.ofFinite (Transcript s)
    cases t with
    | prover M =>
      rw [treeValue_cons_prover, treeValue_cons_prover, abs_sub_le_iff]
      have hside (u v : Transcript (.prover M :: s) → ℝ) (huv : ∀ τ, |u τ - v τ| ≤ δ) :
          (⨆ m : M, treeValue s smp (fun τ => u (m, τ))) -
            (⨆ m : M, treeValue s smp (fun τ => v (m, τ))) ≤ δ := by
        rw [sub_le_iff_le_add]
        refine ciSup_le fun m => ?_
        have hstep := (abs_sub_le_iff.mp (ih smp _ _ fun τ => huv (m, τ))).1
        have hle := le_ciSup (f := fun m' : M => treeValue s smp (fun τ => v (m', τ)))
          (Set.Finite.bddAbove (Set.finite_range _)) m
        linarith
      exact ⟨hside f g hfg, hside g f fun τ => abs_sub_comm (g τ) (f τ) ▸ hfg τ⟩
    | verifier Q =>
      rcases smp with ⟨μ, smp'⟩
      rw [treeValue_cons_verifier, treeValue_cons_verifier, tsum_fintype, tsum_fintype,
        ← Finset.sum_sub_distrib]
      have hrew : ∑ q : Q,
          ((μ q).toReal * treeValue s smp' (fun τ => f (q, τ)) -
            (μ q).toReal * treeValue s smp' (fun τ => g (q, τ))) =
          ∑ q : Q, (μ q).toReal *
            (treeValue s smp' (fun τ => f (q, τ)) - treeValue s smp' (fun τ => g (q, τ))) :=
        Finset.sum_congr rfl fun q _ => (mul_sub _ _ _).symm
      rw [hrew]
      exact abs_sum_toReal_mul_le_of_support μ fun q _ => ih smp' _ _ fun τ => hfg (q, τ)

/-- Strict `1`-Lipschitz stability of `treeValue` on a finite nonempty transcript space. -/
private theorem abs_treeValue_sub_lt (s : RoundSpec) [Finite (Transcript s)]
    [Nonempty (Transcript s)] (smp : PerVerifier PMF s) (f g : Transcript s → ℝ) {γ : ℝ}
    (hfg : ∀ τ, |f τ - g τ| < γ) :
    |treeValue s smp f - treeValue s smp g| < γ := by
  let : Fintype (Transcript s) := Fintype.ofFinite (Transcript s)
  obtain ⟨τ₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun τ : Transcript s => |f τ - g τ|) Finset.univ_nonempty
  exact (abs_treeValue_sub_le s smp f g fun τ => hmax τ (Finset.mem_univ τ)).trans_lt (hfg τ₀)

/-! ### Empirical frequencies and Chiesa-Gur AM lifting -/

open Classical in
/-- **Chiesa-Gur AM lifted tester** [ChiesaGur2018, Section 5.2]: on `m * V.samples` samples split
into `m` blocks of size `V.samples`, evaluates `V.decide τ` on every block and transcript, computes
`treeValue s V.samplers` on the empirical acceptance frequencies
`empiricalFrequency {true} (fun i => Y i τ)`, and accepts iff it is at least `thresh`. -/
@[expose] noncomputable def amLiftedTester {s : RoundSpec} [Fintype (Transcript s)]
    (V : DistAMVerifier α s) (m : ℕ) (thresh : ℝ) :
    (Fin (m * V.samples) → α) → PMF Bool :=
  fun x =>
    (pi fun i : Fin m => pi fun τ : Transcript s =>
      V.decide τ fun j => x (finProdFinEquiv (i, j))).map
      fun Y => decide (thresh ≤ treeValue s V.samplers
        fun τ => empiricalFrequency {true} fun i => Y i τ)

/-- Joint distribution of the `m × Transcript s` Boolean outcome matrix produced on `m` independent
blocks of `V.samples` draws from `p`. -/
private noncomputable def amBlockOutcomes {s : RoundSpec} [Fintype (Transcript s)]
    (V : DistAMVerifier α s) (m : ℕ) (p : PMF α) : PMF (Fin m → Transcript s → Bool) :=
  (iid p (m * V.samples)).bind fun x =>
    pi fun i : Fin m => pi fun τ : Transcript s =>
      V.decide τ fun j => x (finProdFinEquiv (i, j))

/-- For every fixed transcript `τ`, column `τ` of `amBlockOutcomes` consists of `m` i.i.d. draws of
`(iid p V.samples).bind (V.decide τ)`. -/
private theorem amBlockOutcomes_map_eval {s : RoundSpec} [Fintype (Transcript s)]
    (V : DistAMVerifier α s) (m : ℕ) (p : PMF α) (τ : Transcript s) :
    (amBlockOutcomes V m p).map (fun Y i => Y i τ) =
      pi fun _ : Fin m => (iid p V.samples).bind (V.decide τ) := by
  have h1 : amBlockOutcomes V m p =
      (iid (iid p V.samples) m).bind fun B =>
        piFin fun i : Fin m => pi fun τ' : Transcript s => V.decide τ' (B i) := by
    have hblk : amBlockOutcomes V m p =
        ((iid p (m * V.samples)).map
          (Cslib.BitString.block (α := α) (m := m) (k := V.samples))).bind fun B =>
            pi fun i : Fin m => pi fun τ' : Transcript s => V.decide τ' (B i) := by
      rw [PMF.bind_map]
      rfl
    rw [hblk, iid_map_block]
    exact congrArg _ (funext fun B => (piFin_eq_pi _).symm)
  rw [h1, ← piFin_const,
    piFin_bind (p := fun _ : Fin m => iid p V.samples)
      (K := fun _ x => pi fun τ' : Transcript s => V.decide τ' x),
    piFin_const]
  rw [← iid_map ((iid p V.samples).bind fun x => pi fun τ' => V.decide τ' x) (fun w => w τ) m,
    iid_eq_pi]
  refine congrArg pi (funext fun _ => ?_)
  rw [PMF.map_bind]
  exact congrArg _ (funext fun x => pi_map_eval _ τ)

/-- Simultaneous Hoeffding union bound: across all transcripts `τ : Transcript s`, the probability
that some empirical frequency deviates from `acceptProb (V.decide τ) p` by at least `γ` is at most
`2 * |Transcript s| * exp (-2 * m * γ ^ 2)`. -/
private theorem amBlockOutcomes_far_le {s : RoundSpec} [Fintype (Transcript s)]
    (V : DistAMVerifier α s) {m : ℕ} (hm : 0 < m) (p : PMF α) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((amBlockOutcomes V m p).toOuterMeasure
      {Y | ∃ τ : Transcript s,
        γ ≤ |empiricalFrequency {true} (fun i => Y i τ) -
          Cslib.DistributionTesting.acceptProb (V.decide τ) p|}).toReal ≤
      2 * (Fintype.card (Transcript s) : ℝ) * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
  let bad (τ : Transcript s) : Set (Fin m → Transcript s → Bool) :=
    {Y | γ ≤ |empiricalFrequency {true} (fun i => Y i τ) -
      Cslib.DistributionTesting.acceptProb (V.decide τ) p|}
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsingle (τ : Transcript s) (_ : τ ∈ Finset.univ) :
      ((amBlockOutcomes V m p).toOuterMeasure (bad τ)).toReal ≤
        2 * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
    let q : PMF Bool := (iid p V.samples).bind (V.decide τ)
    have hhoef := iid_bool_count_far_le hm q (ε := (m : ℝ) * γ) (by positivity)
    rw [← amBlockOutcomes_map_eval V m p τ, PMF.toOuterMeasure_map_apply] at hhoef
    have hset : (fun Y : Fin m → Transcript s → Bool => fun i => Y i τ) ⁻¹'
        {v | (m : ℝ) * γ ≤
          |((Finset.univ.filter fun t => v t = true).card : ℝ) - m * (q true).toReal|} =
        bad τ := by
      ext Y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, bad, empiricalFrequency_eq,
        Set.mem_singleton_iff, Finset.sum_boole, q, Cslib.DistributionTesting.acceptProb_eq]
      have hmul :
          ((Finset.univ.filter fun i : Fin m => Y i τ = true).card : ℝ) -
              (m : ℝ) * (((iid p V.samples).bind (V.decide τ)) true).toReal =
            (m : ℝ) * (((Finset.univ.filter fun i : Fin m => Y i τ = true).card : ℝ) / (m : ℝ) -
              (((iid p V.samples).bind (V.decide τ)) true).toReal) := by
        field_simp [hmR.ne']
      rw [hmul, abs_mul, abs_of_pos hmR, mul_le_mul_iff_right₀ hmR]
    rw [hset] at hhoef
    exact hhoef.trans_eq (congrArg (2 * Real.exp ·) (by field_simp [hmR.ne']))
  have hunion := toOuterMeasure_toReal_le_card_mul (amBlockOutcomes V m p) Finset.univ bad
    (E := {Y | ∃ τ : Transcript s, Y ∈ bad τ})
    (fun _ ⟨τ, hτ⟩ => ⟨τ, Finset.mem_univ τ, hτ⟩) hsingle
  simpa only [bad, Set.mem_ofPred_eq, Finset.card_univ, mul_left_comm, mul_assoc] using
    hunion

/-- General-gap AM lifting theorem: for any `s_prob < c_prob` and block count `m` satisfying
the Hoeffding union bound at margin `(c_prob - s_prob) / 2`,
`amLiftedTester V m ((c_prob + s_prob) / 2)` is a proof-free `IsTester` for `P` at proximity `ε`. -/
theorem isTester_amLiftedTester [Fintype α] {s : RoundSpec} [Fintype (Transcript s)]
    [Nonempty (Transcript s)] {V : DistAMVerifier α s} {P : Set (PMF α)} {ε c_prob s_prob : ℝ}
    (hV : IsAMDistIP V P ε c_prob s_prob) (hgap : s_prob < c_prob) {m : ℕ}
    (herr : 2 * (Fintype.card (Transcript s) : ℝ) *
      Real.exp (-2 * (m : ℝ) * ((c_prob - s_prob) / 2) ^ 2) ≤ 1 / 3) :
    Cslib.DistributionTesting.IsTester
      (amLiftedTester V m ((c_prob + s_prob) / 2)) P ε := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    have : (1 : ℝ) ≤ Fintype.card (Transcript s) := Nat.one_le_cast.mpr Fintype.card_pos
    simp only [hm0, CharP.cast_eq_zero, mul_zero, zero_mul, Real.exp_zero, mul_one] at herr
    linarith
  let thresh : ℝ := (c_prob + s_prob) / 2
  let γ : ℝ := (c_prob - s_prob) / 2
  have hγ : 0 < γ := half_pos (sub_pos.mpr hgap)
  let emp (Y : Fin m → Transcript s → Bool) (τ : Transcript s) : ℝ :=
    empiricalFrequency {true} fun i => Y i τ
  let truePay (p : PMF α) (τ : Transcript s) : ℝ :=
    Cslib.DistributionTesting.acceptProb (V.decide τ) p
  let A : Set (Fin m → Transcript s → Bool) := {Y | thresh ≤ treeValue s V.samplers (emp Y)}
  let bad (p : PMF α) : Set (Fin m → Transcript s → Bool) :=
    {Y | ∃ τ : Transcript s, γ ≤ |emp Y τ - truePay p τ|}
  have hacc (p : PMF α) :
      Cslib.DistributionTesting.acceptProb (amLiftedTester V m thresh) p =
        ((amBlockOutcomes V m p).toOuterMeasure A).toReal := by
    rw [Cslib.DistributionTesting.acceptProb_eq, ← PMF.toOuterMeasure_apply_singleton]
    have hlaw : (iid p (m * V.samples)).bind (amLiftedTester V m thresh) =
        (amBlockOutcomes V m p).map fun Y => @decide (Y ∈ A) (Classical.propDecidable _) := by
      rw [amBlockOutcomes, PMF.map_bind]
      rfl
    rw [hlaw, PMF.toOuterMeasure_map_apply]
    congr 2
    ext Y
    simp
  have hlip (p : PMF α) (Y : Fin m → Transcript s → Bool) (hgood : Y ∉ bad p) :
      |treeValue s V.samplers (emp Y) - treeValue s V.samplers (truePay p)| < γ := by
    simp only [bad, Set.mem_ofPred_eq, not_exists, not_le] at hgood
    exact abs_treeValue_sub_lt s V.samplers _ _ hgood
  refine ⟨fun p hp => ?_, fun p hfar => ?_⟩
  · obtain ⟨P_hon, hP⟩ := hV.complete p hp
    have hv : c_prob ≤ treeValue s V.samplers (truePay p) :=
      (V.acceptProb_eq_expect_decide p P_hon ▸ hP).trans
        (expectPayoff_le_treeValue s V.samplers P_hon _)
    have hsub : Aᶜ ⊆ bad p := fun Y hY => by_contra fun hgood =>
      hY (show thresh ≤ treeValue s V.samplers (emp Y) by
        dsimp only [thresh, γ] at *
        linarith [(abs_lt.mp (hlip p Y hgood)).1])
    have hfail := (toOuterMeasure_toReal_mono (amBlockOutcomes V m p) hsub).trans
      ((amBlockOutcomes_far_le V hm p hγ.le).trans herr)
    rw [hacc p]
    linarith [toOuterMeasure_toReal_add_compl (amBlockOutcomes V m p) A]
  · obtain ⟨P_opt, hP_opt⟩ := exists_proverStrategy_expectPayoff_eq_treeValue s V.samplers
      (truePay p)
    have hv : treeValue s V.samplers (truePay p) ≤ s_prob :=
      (hP_opt.symm.trans (V.acceptProb_eq_expect_decide p P_opt).symm).trans_le
        (hV.sound p hfar P_opt)
    have hsub : A ⊆ bad p := fun Y hY => by_contra fun hgood =>
      (show treeValue s V.samplers (emp Y) < thresh by
        dsimp only [thresh, γ] at *
        linarith [(abs_lt.mp (hlip p Y hgood)).2]).not_ge hY
    rw [hacc p]
    exact (toOuterMeasure_toReal_mono (amBlockOutcomes V m p) hsub).trans
      ((amBlockOutcomes_far_le V hm p hγ.le).trans herr)

/-- **Chiesa-Gur AM lifting theorem** [ChiesaGur2018, Theorem 5, p. 53:5]: every `r`-round
public-coin AM distribution tester with communication complexity at most `c` bits
(`HasCommBound s c`) and `s` samples induces a proof-free `IsTester` using `18 * (c + 3) * s`
samples (`O((c + 1) * s)`). -/
theorem am_lifting_to_tester [Fintype α] {s : RoundSpec} {V : DistAMVerifier α s}
    {P : Set (PMF α)} {ε : ℝ} {c : ℕ}
    (hcomm : HasCommBound s c)
    (hV : IsAMDistIP V P ε (2 / 3) (1 / 3)) :
    ∃ T : (Fin (18 * (c + 3) * V.samples) → α) → PMF Bool,
      Cslib.DistributionTesting.IsTester T P ε := by
  by_cases hne : Nonempty (Transcript s)
  · have : Finite (Transcript s) := hcomm.finite
    let : Fintype (Transcript s) := Fintype.ofFinite (Transcript s)
    let m : ℕ := 18 * (c + 3)
    have hcardR : (Fintype.card (Transcript s) : ℝ) ≤ (2 : ℝ) ^ c := by
      exact_mod_cast hcomm.fintypeCard_le
    have herr : 2 * (Fintype.card (Transcript s) : ℝ) *
        Real.exp (-2 * (m : ℝ) * (((2 / 3 : ℝ) - 1 / 3) / 2) ^ 2) ≤ 1 / 3 := by
      have hexp : -2 * (m : ℝ) * (((2 / 3 : ℝ) - 1 / 3) / 2) ^ 2 = -((c : ℝ) + 3) := by
        dsimp only [m]
        push_cast
        ring
      rw [hexp]
      calc 2 * (Fintype.card (Transcript s) : ℝ) * Real.exp (-((c : ℝ) + 3))
          ≤ (2 : ℝ) ^ (c + 1) * Real.exp (-((c : ℝ) + 3)) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ ≤ Real.exp ((c + 1 : ℕ) : ℝ) * Real.exp (-((c : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_right (Real.two_pow_le_exp (c + 1)) (Real.exp_pos _).le
        _ = Real.exp (-2) := by
            rw [← Real.exp_add]
            push_cast
            ring_nf
        _ ≤ 1 / 3 := Real.exp_neg_two_le_one_third
    exact ⟨amLiftedTester V m (((2 / 3 : ℝ) + 1 / 3) / 2),
      isTester_amLiftedTester hV (by norm_num) herr⟩
  · refine ⟨fun _ => PMF.pure false, ⟨fun p hp => False.elim ?_, fun p _ => ?_⟩⟩
    · obtain ⟨P_hon, -⟩ := hV.complete p hp
      obtain ⟨τ, -⟩ := (runPublicCoin s V.samplers P_hon).support_nonempty
      exact hne ⟨τ⟩
    · rw [Cslib.DistributionTesting.acceptProb_eq, PMF.bind_const,
        PMF.pure_apply_of_ne _ _ (by decide), ENNReal.toReal_zero]
      norm_num

/-! ### Non-vacuity and concrete-parameter witnesses -/

/-- Turn-order witness for `treeValue`: matching a fair verifier coin has `treeValue = 1` when the
verifier moves first (`[.verifier Bool, .prover Bool]`) and `treeValue = 1 / 2` when the prover
commits first (`[.prover Bool, .verifier Bool]`). -/
private example :
    ∃ fair : PMF Bool,
      treeValue [.verifier Bool, .prover Bool] (fair, ())
        (fun τ => if τ.1 = τ.2.1 then (1 : ℝ) else 0) = 1 ∧
      treeValue [.prover Bool, .verifier Bool] (fair, ())
        (fun τ => if τ.1 = τ.2.1 then (1 : ℝ) else 0) = 1 / 2 := by
  let fair : PMF Bool :=
    PMF.ofFintype (fun _ => (1 / 2 : ENNReal)) <| by
      rw [Fintype.sum_bool]
      exact ENNReal.add_halves 1
  have hfair (b : Bool) : (fair b).toReal = 1 / 2 := by simp [fair]
  refine ⟨fair, ?_, ?_⟩
  · rw [treeValue_cons_verifier, tsum_fintype, Fintype.sum_bool]
    have hbranch (q : Bool) :
        treeValue [.prover Bool] () (fun τ => if q = τ.1 then (1 : ℝ) else 0) = 1 := by
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun m => ?_
        rw [treeValue_nil]
        dsimp only
        split_ifs <;> norm_num
      · have h := le_ciSup (Set.Finite.bddAbove (Set.finite_range
          (fun m : Bool => treeValue [] () (fun _ => if q = m then (1 : ℝ) else 0)))) q
        simpa using h
    rw [hbranch true, hbranch false, hfair true, hfair false]
    norm_num
  · rw [treeValue_cons_prover]
    have hbranch (m : Bool) :
        treeValue [.verifier Bool] (fair, ())
          (fun τ => if m = τ.1 then (1 : ℝ) else 0) = 1 / 2 := by
      rw [treeValue_cons_verifier, tsum_fintype, Fintype.sum_bool]
      cases m <;> simp [hfair]
    simp_rw [hbranch]
    exact ciSup_const

/-- Non-vacuity witness: lifting a 2-turn, 2-bit, 1-sample public-coin AM verifier for
`{PMF.pure true}` on `Bool` at `ε = 2 / 3` yields a proof-free `IsTester` using `90` samples. -/
private example :
    ∃ T : (Fin 90 → Bool) → PMF Bool,
      Cslib.DistributionTesting.IsTester T {PMF.pure true} (2 / 3) := by
  let V : DistAMVerifier Bool [.verifier Bool, .prover Bool] :=
    ⟨1, (uniformOfFintype Bool, ()),
      fun τ x => PMF.pure (decide (τ.1 = τ.2.1) && x 0)⟩
  have hdec_le (τ : Transcript [.verifier Bool, .prover Bool]) (p : PMF Bool) :
      Cslib.DistributionTesting.acceptProb (V.decide τ) p ≤ (p true).toReal := by
    have h1 : Cslib.DistributionTesting.acceptProb (fun x : Fin 1 → Bool => PMF.pure (x 0)) p =
        (p true).toReal := by
      rw [Cslib.DistributionTesting.acceptProb_eq]
      simp [iid]
    rw [← h1, Cslib.DistributionTesting.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [PMF.bind_apply]
    refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
    dsimp only [V]
    cases decide (τ.1 = τ.2.1) <;> cases x 0 <;> simp
  have hV : IsAMDistIP V {PMF.pure true} (2 / 3) (2 / 3) (1 / 3) := by
    refine ⟨fun p hp => ?_, fun p hfar P_adv => ?_⟩
    · rw [Set.mem_singleton_iff.mp hp]
      refine ⟨fun q => PMF.pure (PMF.pure (q, ())), ?_⟩
      have hrun : runPublicCoin [.verifier Bool, .prover Bool] V.samplers
          (fun q => PMF.pure (PMF.pure (q, ()))) =
          (uniformOfFintype Bool).map fun q => (q, q, ()) := by
        dsimp only [V]
        rw [runPublicCoin_cons_verifier]
        simp [PMF.map, Function.comp_def]
      rw [DistAMVerifier.acceptProb_eq_expect_decide, tsum_fintype, hrun, sum_map_mul]
      have h1 (q : Bool) :
          Cslib.DistributionTesting.acceptProb (V.decide (q, q, ())) (PMF.pure true) = 1 := by
        rw [Cslib.DistributionTesting.acceptProb_eq]
        simp [V, iid]
      simp_rw [h1]
      rw [sum_toReal_mul_const]
      norm_num
    · rw [DistAMVerifier.acceptProb_eq_expect_decide, tsum_fintype]
      refine (sum_toReal_mul_le_of_support _ fun τ _ => hdec_le τ p).trans ?_
      have hdist : 2 / 3 ≤ dist p (PMF.pure true) := hfar (PMF.pure true) rfl
      have hsum1 : (p true).toReal + (p false).toReal = 1 := by
        simpa only [Fintype.sum_bool] using sum_toReal p
      rw [dist_eq, Fintype.sum_bool, PMF.pure_apply_self,
        PMF.pure_apply_of_ne _ _ (by decide), ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero,
        abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonpos (sub_nonpos.mpr (toReal_apply_le_one p true))] at hdist
      linarith
  have hcomm : HasCommBound [.verifier Bool, .prover Bool] 2 :=
    ((hasCommBound_nil.cons (t := .prover Bool) (c₁ := 1) inferInstance (by simp)).cons
      (t := .verifier Bool) (c₁ := 1) inferInstance (by simp)).mono (by omega)
  exact am_lifting_to_tester hcomm hV

end Cslib.DistributionTesting.Interactive
