/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.Basic
import CslibFrontier.Languages.Probabilistic.SampleEach
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith

/-!
# Locally decodable codes are smooth

Katz and Trevisan [KatzTrevisan2000, Theorem 1] observed that a local decoder can be made smooth: a
`(q, δ, ε)` local decoder yields a `(q, q / δ, ε)` smooth decoder (restated as [Kerenidis and
de Wolf, Theorem 9][KerenidisDeWolf2004], arXiv:quant-ph/0208062v2, for non-adaptive decoders).
The decoder reads at most `q` positions in expectation, so at most `δ |P|` positions are *heavy*,
read more than `q / (δ |P|)` times in expectation (`Code.card_heavyPositions_le`). The smooth
decoder runs the local decoder but answers the queries to heavy positions itself, from a fixed word
`z`, without reading them (`Code.mask`). Run on the codeword `C x`, it behaves as the local decoder
run on the word that agrees with `z` on the heavy positions and with `C x` elsewhere, which differs
from `C x` on at most `δ |P|` positions, so it still outputs each bit with probability `1 / 2 + ε`;
and it reads no heavy position, while it reads every other position as often as the local decoder,
whose reads do not depend on the word, does against `z`.

For non-adaptive decoders (`Code.IsNonadaptive q`, including `Code.nonadaptive`,
`Code.nonadaptivePlan`, and every one-query decoder over a finite alphabet), masking heavy
positions preserves non-adaptivity and incurs no loss in advantage
(`Code.isSmoothDecoder_mask_heavyPositions`).

For an arbitrary adaptive `q`-query decoder over a finite nonempty alphabet `Γ`, guessing the
answers to the first `q - 1` queries uniformly at random (aborting to a fair coin flip on any
mismatch, and padding early stops to match the attenuation factor) yields an explicit non-adaptive
query plan (`Code.NonadaptivePlan`, `Code.nonadaptivize`) whose output bias is scaled by exactly
`|Γ| ^ -(q - 1)` (`Code.toReal_decodeLaw_nonadaptivize`) [Yekhanin2012]. Masking its heavy
positions therefore smooths any adaptive `(q, δ, ε)` local decoder into a non-adaptive
`(q, q / δ, ε / |Γ| ^ (q - 1))` smooth decoder (`Code.IsLocalDecoder.isSmoothDecoder_adaptive`,
`Code.IsLocallyDecodable.isSmoothCode`). Smoothness is measured here by expected reads, which bounds
the probability of reading each position.

## Main definitions

* `Cslib.Code.mask`: answer the queries to some positions from a fixed word.
* `Cslib.Code.heavyPositions`: the positions read more often than a threshold.
* `Cslib.Code.nonadaptivizePlan`, `Cslib.Code.nonadaptivize`: adaptive-to-non-adaptive reduction
  scaling output bias by `|Γ| ^ -(q - 1)`.

## Main results

* `Cslib.Code.isSmoothDecoder_mask_heavyPositions`: **non-adaptive local decoders become smooth**
  after masking their heavy positions [KatzTrevisan2000].
* `Cslib.Code.IsLocalDecoder.isSmoothCode`: a locally decodable code with a non-adaptive decoder is
  smooth with no advantage loss.
* `Cslib.Code.IsLocalDecoder.isSmoothCode_of_one`: every one-query locally decodable code is
  smooth.
* `Cslib.Code.toReal_decodeLaw_nonadaptivize`: exact output-law attenuation of `nonadaptivize`.
* `Cslib.Code.IsLocalDecoder.nonadaptivize`: every adaptive `(q, δ, ε)` local decoder yields a
  non-adaptive `(q, δ, ε / |Γ| ^ (q - 1))` local decoder.
* `Cslib.Code.isSmoothDecoder_mask_nonadaptivePlan`: masking a non-adaptive local decoder yields a
  non-adaptive smooth decoder with no advantage loss.
* `Cslib.Code.IsLocallyDecodable.isSmoothCode`: **every `(q, δ, ε)` locally decodable code**,
  adaptive or not, is a `(q, q / δ, ε / |Γ| ^ (q - 1))` smooth code.

## References

* [J. Katz, L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*][KatzTrevisan2000]
* [I. Kerenidis, R. de Wolf, *Exponential lower bound for 2-query locally decodable codes via a
  quantum argument*][KerenidisDeWolf2004], numbering of arXiv:quant-ph/0208062v2
* [S. Yekhanin, *Locally decodable codes*][Yekhanin2012]
-/

public section

open scoped ENNReal

namespace Cslib.Code

open OracleComp ProbOracleComp

variable {ι P Γ α : Type}

/-! ### Zero-query decoders -/

/-- Strip unreachable external query branches from a zero-query program to obtain a closed
probabilistic computation. -/
private def stripQueries {α : Type} :
    (prog : ProbOracleComp (fun _ : P => Γ) α) → prog.IsQueryBounded 0 → ProbComp α
  | .pure a, _ => pure a
  | .liftBind (.inl k) cont, hq => do
    let c ← ProbComp.unifFin k
    stripQueries (cont c) ((IsCostBounded.liftBind_iff.mp hq).2 c)
  | .liftBind (.inr _) _, hq =>
    False.elim (by have h := (IsCostBounded.liftBind_iff.mp hq).1; simp at h)

private theorem decodeTraceLaw_stripQueries {α : Type} (prog : ProbOracleComp (fun _ : P => Γ) α)
    (hq : prog.IsQueryBounded 0) (y : P → Γ) :
    decodeTraceLaw prog y = (ProbComp.eval (stripQueries prog hq)).map ([], ·) := by
  induction prog with
  | pure a => simp [stripQueries, decodeTraceLaw_pure]
  | liftBind q' cont ih =>
    cases q' with
    | inl k =>
      change (ProbComp.unifOracle k).bind (fun c => decodeTraceLaw (cont c) y) =
        (ProbComp.eval (ProbComp.unifFin k >>= fun c => stripQueries (cont c) _)).map ([], ·)
      rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.map_bind]
      exact congrArg _ (funext fun c => ih c _)
    | inr j => exact absurd (IsCostBounded.liftBind_iff.mp hq).1 (by simp)

private theorem eval_stripQueries {α : Type} (prog : ProbOracleComp (fun _ : P => Γ) α)
    (hq : prog.IsQueryBounded 0) (y : P → Γ) :
    ProbComp.eval (stripQueries prog hq) = decodeLaw prog y := by
  rw [← map_snd_decodeTraceLaw, decodeTraceLaw_stripQueries _ hq y, PMF.map_comp]
  exact (PMF.map_id _).symm

/-- A program making no query has the same output law against every word. -/
theorem decodeLaw_eq_of_isQueryBounded_zero {program : ProbOracleComp (fun _ : P => Γ) α}
    (hq : program.IsQueryBounded 0) (y y' : P → Γ) :
    decodeLaw program y = decodeLaw program y' := by
  rw [← eval_stripQueries program hq y, ← eval_stripQueries program hq y']

section Oblivious

variable [DecidableEq P]

/-- Answer a query to the position `j` from `z` if `j ∈ H`, and query it otherwise. -/
private noncomputable def maskAnswer (H : Finset P) (z : P → Γ) (j : P) :
    ProbOracleComp (fun _ : P => Γ) Γ :=
  if j ∈ H then pure (z j) else ProbOracleComp.query j

/-- Answer a query to a position of `H` from the word `z`, and pass every other call through. -/
private noncomputable def maskHandler (H : Finset P) (z : P → Γ) :
    (q : ℕ ⊕ P) → ProbOracleComp (fun _ : P => Γ) (probOracleSpec (fun _ : P => Γ) q) :=
  sumHandler (fun n => OracleComp.query (spec := probOracleSpec fun _ : P => Γ) (.inl n))
    (maskAnswer H z)

/-- Run `program`, answering its queries to the positions of `H` from the word `z` instead of
querying them. -/
noncomputable def mask (H : Finset P) (z : P → Γ) (program : ProbOracleComp (fun _ : P => Γ) α) :
    ProbOracleComp (fun _ : P => Γ) α :=
  interpret (maskHandler H z) program

/-- The word that agrees with `z` on `H` and with `y` elsewhere. -/
def splice (H : Finset P) (z y : P → Γ) : P → Γ := fun j => if j ∈ H then z j else y j

section Mask

variable (H : Finset P) (z : P → Γ)

/-- Masking makes no more queries. -/
theorem isQueryBounded_mask {program : ProbOracleComp (fun _ : P => Γ) α} {q : ℕ}
    (hq : program.IsQueryBounded q) : (mask H z program).IsQueryBounded q := by
  refine hq.interpret fun q' => ?_
  cases q' with
  | inl n => exact IsCostBounded.query (Sum.inl n)
  | inr j =>
    change IsCostBounded _ (maskAnswer H z j) 1
    rw [maskAnswer]
    split_ifs
    · exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · exact IsQueryBounded.query j

/-- Running `mask H z program` against `y` runs `program` against `splice H z y` and filters the
query trace to positions outside `H`. -/
theorem decodeTraceLaw_mask (program : ProbOracleComp (fun _ : P => Γ) α) (y : P → Γ) :
    decodeTraceLaw (mask H z program) y =
      (decodeTraceLaw program (splice H z y)).map fun p => (p.1.filter (· ∉ H), p.2) := by
  induction program with
  | pure a =>
    change PMF.pure ([], a) = (PMF.pure ([], a)).map _
    rw [PMF.pure_map, List.filter_nil]
  | liftBind q' cont ih =>
    cases q' with
    | inl n =>
      change (ProbComp.unifOracle n).bind (fun c => decodeTraceLaw (mask H z (cont c)) y) = _
      rw [decodeTraceLaw, PMF.map_bind]
      exact congrArg _ (funext ih)
    | inr j =>
      change decodeTraceLaw (maskAnswer H z j >>= fun a => mask H z (cont a)) y = _
      rw [maskAnswer, decodeTraceLaw, PMF.map_comp]
      by_cases hj : j ∈ H
      · simp [hj, splice, ih, Function.comp_def]
      · simp [hj, splice, ih, decodeTraceLaw_bind, decodeTraceLaw_query, PMF.map_comp,
          Function.comp_def]

/-- The masked program run against `y` is the program run against `y` spliced with `z` on `H`. -/
theorem decodeLaw_mask (program : ProbOracleComp (fun _ : P => Γ) α) (y : P → Γ) :
    decodeLaw (mask H z program) y = decodeLaw program (splice H z y) := by
  simp only [← map_snd_decodeTraceLaw, decodeTraceLaw_mask, PMF.map_comp, Function.comp_def]

/-- The masked program reads no position of `H`, and reads every other position as often as the
program run against the spliced word. -/
theorem expectedReads_mask (program : ProbOracleComp (fun _ : P => Γ) α) (y : P → Γ) (j : P) :
    expectedReads (mask H z program) y j =
      if j ∈ H then 0 else expectedReads program (splice H z y) j := by
  rw [expectedReads_eq_tsum_decodeTraceLaw, decodeTraceLaw_mask, Probability.PMF.tsum_map_mul,
    expectedReads_eq_tsum_decodeTraceLaw]
  by_cases hj : j ∈ H
  · have hzero (l : List P) : (l.filter (· ∉ H)).count j = 0 :=
      List.count_eq_zero_of_not_mem (by simp [hj])
    simp only [hzero, hj, ↓reduceIte, Nat.cast_zero, mul_zero, tsum_zero]
  · simp [hj]

/-- The spliced word differs from `y` only on `H`. -/
theorem hammingDist_splice_le [Fintype P] [DecidableEq Γ] (y : P → Γ) :
    hammingDist (splice H z y) y ≤ H.card := by
  exact Finset.card_le_card fun j hj => by_contra fun hjH =>
    (Finset.mem_filter.mp hj).2 (by rw [splice, ite_eq_right hjH])

end Mask

/-! ### Heavy positions -/

section Heavy

variable [Fintype P]

/-- The positions that `program`, run against `z`, reads more than `c / |P|` times in
expectation. -/
noncomputable def heavyPositions (program : ProbOracleComp (fun _ : P => Γ) α) (z : P → Γ)
    (c : ℝ) : Finset P :=
  {j | c / (Fintype.card P : ℝ) < (expectedReads program z j).toReal}

/-- **Few positions are heavy**: a program making at most `q` queries reads more than
`q / (δ |P|)` times in expectation at most `δ |P|` positions. -/
theorem card_heavyPositions_le {program : ProbOracleComp (fun _ : P => Γ) α} {q : ℕ}
    (hq : program.IsQueryBounded q) (z : P → Γ) {δ : ℝ} (hδ : 0 < δ) :
    ((heavyPositions program z (q / δ)).card : ℝ) ≤ δ * Fintype.card P := by
  set H := heavyPositions program z (q / δ)
  set n : ℝ := (Fintype.card P : ℝ)
  set w : P → ℝ := fun j => (expectedReads program z j).toReal
  have hsum : ∑ j, w j ≤ q := by
    rw [← ENNReal.toReal_sum fun j _ => expectedReads_ne_top hq z j]
    exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top q) (sum_expectedReads_le hq z)).trans_eq
      (ENNReal.toReal_natCast q)
  have hsumH : ∑ j ∈ H, w j ≤ q :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
      fun _ _ _ => ENNReal.toReal_nonneg).trans hsum
  rcases H.eq_empty_or_nonempty with hH | hne
  · rw [hH, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hδ.le (Nat.cast_nonneg _)
  · have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hne.choose⟩)
    have hlt : H.card * (q / δ / n) < q := by
      simpa using (Finset.sum_lt_sum_of_nonempty hne
        fun j hj => (Finset.mem_filter.mp hj).2).trans_le hsumH
    have hmul : (H.card : ℝ) * q < (δ * n) * q := by
      have h := mul_lt_mul_of_pos_right hlt (mul_pos hδ hn)
      rwa [mul_assoc, div_div, div_mul_cancel₀ _ (mul_pos hδ hn).ne', mul_comm (q : ℝ)] at h
    exact (lt_of_mul_lt_mul_right hmul (Nat.cast_nonneg q)).le

end Heavy

/-! ### Masking non-adaptive plans and smoothing -/

namespace NonadaptivePlan

/-- Mask the positions in `H` using the fixed word `z`: queries to `H` are skipped and answered
directly from `z`. -/
def mask {q : ℕ} (H : Finset P) (z : P → Γ) (plan : NonadaptivePlan P Γ q) :
    NonadaptivePlan P Γ q where
  queries k := match plan.queries k with
    | none => none
    | some j => if j ∈ H then none else some j
  decide vals := plan.decide fun k => match plan.queries k with
    | none => none
    | some j => if j ∈ H then some (z j) else vals k

theorem eval_mask {q : ℕ} (H : Finset P) (z : P → Γ)
    (plan : NonadaptivePlan P Γ q) (y : P → Γ) :
    (plan.mask H z).eval y = plan.eval (splice H z y) := by
  simp only [eval, mask]
  refine congrArg plan.decide (funext fun k => ?_)
  cases hk : plan.queries k with
  | none => rfl
  | some j =>
    by_cases hj : j ∈ H <;> simp [splice, hj]

theorem querySet_mask {q : ℕ} (H : Finset P) (z : P → Γ)
    (plan : NonadaptivePlan P Γ q) :
    (plan.mask H z).querySet = plan.querySet \ H := by
  ext j
  simp only [mem_querySet_iff, Finset.mem_sdiff, mask]
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨⟨k, hqk⟩, hj⟩ => ⟨k, by simp [hqk, hj]⟩⟩
  cases hqk : plan.queries k with
  | none => simp [hqk] at hk
  | some j' =>
    simp only [hqk] at hk
    split_ifs at hk with hj'
    exact ⟨⟨k, Option.some.inj hk ▸ hqk⟩, Option.some.inj hk ▸ hj'⟩

end NonadaptivePlan

private theorem filterMap_ofFn_maskQueries (H : Finset P) {q : ℕ} (Q : Fin q → Option P) :
    (List.ofFn fun k => match Q k with
      | none => none
      | some j => if j ∈ H then none else some j).filterMap id =
      ((List.ofFn Q).filterMap id).filter (· ∉ H) := by
  let g : Option P → Option P := fun o =>
    match o with | none => none | some j => if j ∈ H then none else some j
  rw [show (fun k => match Q k with
        | none => none | some j => if j ∈ H then none else some j) = g ∘ Q from rfl,
      ← List.map_ofFn, List.filterMap_map, List.filter_filterMap]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some j => by_cases hj : j ∈ H <;> simp [g, hj, Option.filter]

private theorem decodeTraceLaw_nonadaptivePlan_mask {q : ℕ} (H : Finset P) (z : P → Γ)
    (planLaw : ProbComp (NonadaptivePlan P Γ q)) (y : P → Γ) :
    decodeTraceLaw (nonadaptivePlan (NonadaptivePlan.mask H z <$> planLaw)) y =
      decodeTraceLaw (mask H z (nonadaptivePlan planLaw)) y := by
  rw [decodeTraceLaw_mask, decodeTraceLaw_nonadaptivePlan, decodeTraceLaw_nonadaptivePlan,
    ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · (ProbComp.eval planLaw)) (funext fun plan => ?_)
  exact (Prod.mk.injEq _ _ _ _).mpr ⟨filterMap_ofFn_maskQueries H plan.queries,
    NonadaptivePlan.eval_mask H z plan y⟩

theorem decodeLaw_nonadaptivePlan_mask {q : ℕ} (H : Finset P) (z : P → Γ)
    (planLaw : ProbComp (NonadaptivePlan P Γ q)) (y : P → Γ) :
    decodeLaw (nonadaptivePlan (NonadaptivePlan.mask H z <$> planLaw)) y =
      decodeLaw (nonadaptivePlan planLaw) (splice H z y) := by
  rw [decodeLaw_eq_of_decodeTraceLaw_eq y (decodeTraceLaw_nonadaptivePlan_mask H z planLaw y),
    decodeLaw_mask]

theorem expectedReads_nonadaptivePlan_mask {q : ℕ} (H : Finset P) (z : P → Γ)
    (planLaw : ProbComp (NonadaptivePlan P Γ q)) (y : P → Γ) (j : P) :
    expectedReads (nonadaptivePlan (NonadaptivePlan.mask H z <$> planLaw)) y j =
      if j ∈ H then 0 else expectedReads (nonadaptivePlan planLaw) y j := by
  rw [expectedReads_eq_of_decodeTraceLaw_eq (decodeTraceLaw_nonadaptivePlan_mask H z planLaw y) j,
    expectedReads_mask, (hasObliviousReads_nonadaptivePlan planLaw).expectedReads_eq _ y j]

theorem IsNonadaptive.mask {q : ℕ} (H : Finset P) (z : P → Γ)
    {program : ProbOracleComp (fun _ : P => Γ) Bool} (h : IsNonadaptive q program) :
    IsNonadaptive q (Code.mask H z program) := by
  obtain ⟨hq, planLaw, hlaw⟩ := h
  refine ⟨isQueryBounded_mask H z hq, NonadaptivePlan.mask H z <$> planLaw, fun y => ?_⟩
  rw [decodeTraceLaw_nonadaptivePlan_mask, decodeTraceLaw_mask, decodeTraceLaw_mask,
    hlaw (splice H z y)]

section Smoothing

variable [Fintype P] [DecidableEq Γ]

/-- **Katz–Trevisan smoothing** [KatzTrevisan2000, Theorem 1], as restated in [Kerenidis and
de Wolf, Theorem 9][KerenidisDeWolf2004] (arXiv:quant-ph/0208062v2): a non-adaptive `(q, δ, ε)`
local decoder (`IsNonadaptive q`) becomes a non-adaptive `(q, q / δ, ε)` smooth decoder when the
queries to its heavy positions are answered from a fixed word `z` instead. -/
theorem isSmoothDecoder_mask_heavyPositions {C : (ι → Bool) → P → Γ} {q : ℕ} {δ ε : ℝ}
    {A : LocalDecoder ι P Γ} (hA : IsLocalDecoder C q δ ε A) (hna : ∀ i, IsNonadaptive q (A i))
    (hδ : 0 < δ) (z : P → Γ) :
    IsSmoothDecoder C q (q / δ) ε fun i => mask (heavyPositions (A i) z (q / δ)) z (A i) where
  isQueryBounded i := isQueryBounded_mask _ _ (hA.isQueryBounded i)
  isNonadaptive i := (hna i).mask _ _
  correct x i := by
    rw [decodeLaw_mask]
    exact hA.correct x _ i ((Nat.cast_le.mpr (hammingDist_splice_le _ z (C x))).trans
      (card_heavyPositions_le (hA.isQueryBounded i) z hδ))
  smooth x i j := by
    rw [expectedReads_mask]
    split_ifs with hj
    · rw [ENNReal.toReal_zero]
      exact div_nonneg (div_nonneg (Nat.cast_nonneg _) hδ.le) (Nat.cast_nonneg _)
    · rw [((hna i).hasObliviousReads).expectedReads_eq _ z]
      simpa [heavyPositions] using hj

/-- A locally decodable code with a non-adaptive decoder is smooth with no loss in advantage. -/
theorem IsLocalDecoder.isSmoothCode {C : (ι → Bool) → P → Γ} {q : ℕ} {δ ε : ℝ}
    {A : LocalDecoder ι P Γ} (hA : IsLocalDecoder C q δ ε A) (hna : ∀ i, IsNonadaptive q (A i))
    (hδ : 0 < δ) : IsSmoothCode C q (q / δ) ε :=
  (isSmoothDecoder_mask_heavyPositions hA hna hδ (C fun _ => false)).isSmoothCode

end Smoothing

/-! ### Decoders making one query -/

section OneQuery

/-- A program making no query reads no position. -/
theorem expectedReads_eq_zero_of_isQueryBounded_zero {program : ProbOracleComp (fun _ : P => Γ) α}
    (hq : program.IsQueryBounded 0) (y : P → Γ) (j : P) : expectedReads program y j = 0 := by
  exact le_antisymm (by simpa using expectedReads_le hq y j) bot_le

/-- **A decoder making one query has oblivious reads**: the position it reads is chosen before it
reads anything. -/
theorem hasObliviousReads_of_isQueryBounded_one {program : ProbOracleComp (fun _ : P => Γ) α}
    (hq : program.IsQueryBounded 1) : HasObliviousReads program := by
  refine hasObliviousReads_iff.mpr fun y y' j => ?_
  induction program using OracleComp.induction with
  | pure a => rw [expectedReads_pure, expectedReads_pure]
  | query_bind q' cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    have hcont := (IsCostBounded.liftBind_iff.mp hq).2
    rw [expectedReads_query_bind, expectedReads_query_bind]
    cases q' with
    | inl m =>
      congr 1
      exact tsum_congr fun a => congrArg _ (ih a (hcont a))
    | inr j' =>
      have h0 (a : Γ) : ProbOracleComp.IsQueryBounded (cont a) 0 := hcont a
      simp only [expectedReads_eq_zero_of_isQueryBounded_zero (h0 _), mul_zero]

end OneQuery

end Oblivious

/-! ### Adaptive-to-non-adaptive reduction and general smoothing -/

section Adaptive

open Probability

/-- Output `b` with probability `|Γ| ^ (-k)` and a uniform bit otherwise. -/
private noncomputable def attenuate [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    (k : ℕ) (b : Bool) : ProbComp Bool := do
  let gs ← ProbComp.uniform (Fin k → Γ)
  let u ← ProbComp.uniform Bool
  pure (if ∀ t, gs t = Classical.arbitrary Γ then b else u)

-- The same bias calculation applies to a single guessed answer and to a whole padding vector.
private theorem toReal_uniformGuess {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (correct : G) (p : PMF Bool) (b : Bool) :
    (((PMF.uniformOfFintype G).bind fun g =>
      if g = correct then p else PMF.uniformOfFintype Bool) b).toReal =
      1 / 2 + ((p b).toReal - 1 / 2) / Fintype.card G := by
  have h (g : G) : ((if g = correct then p else PMF.uniformOfFintype Bool) b).toReal =
      1 / 2 + if g = correct then (p b).toReal - 1 / 2 else 0 := by
    split_ifs <;> simp
  rw [PMF.bind_apply_toReal, ← PMF.expect]
  simp_rw [h]
  rw [PMF.expect_add, PMF.expect_const, PMF.expect_ite_const, Fintype.sum_ite_eq',
    PMF.uniformOfFintype_apply_toReal, inv_mul_eq_div]

private theorem toReal_eval_attenuate [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    (k : ℕ) (b b' : Bool) :
    (ProbComp.eval (attenuate (Γ := Γ) k b) b').toReal =
      1 / 2 + ((PMF.pure b b').toReal - 1 / 2) / (Fintype.card Γ : ℝ) ^ k := by
  let g₀ : Fin k → Γ := fun _ => Classical.arbitrary Γ
  have heval : ProbComp.eval (attenuate (Γ := Γ) k b) =
      (PMF.uniformOfFintype (Fin k → Γ)).bind fun gs =>
        if gs = g₀ then PMF.pure b else PMF.uniformOfFintype Bool := by
    rw [attenuate, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg _ (funext fun gs => ?_)
    by_cases h : gs = g₀
    · simp [h, g₀, PMF.map, Function.comp_def]
    · have hn : ¬ ∀ t, gs t = Classical.arbitrary Γ := fun he => h (funext he)
      simp [h, hn]
  rw [heval, toReal_uniformGuess]
  simp

/-- Convert any `q`-query adaptive decoder program into a non-adaptive query-plan sampler by
guessing the answers to the first `q - 1` queries uniformly at random, outputting a fair coin on
any mismatch, and matching the attenuation factor on early stops [Yekhanin2012]. -/
noncomputable def nonadaptivizePlan [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] :
    (q : ℕ) → (prog : ProbOracleComp (fun _ : P => Γ) Bool) → prog.IsQueryBounded q →
      ProbComp (NonadaptivePlan P Γ q)
  | 0, prog, hq => do
    let b ← stripQueries prog hq
    pure ⟨Fin.elim0, fun _ => b⟩
  | 1, .pure b, _ =>
    pure ⟨fun _ => none, fun _ => b⟩
  | 1, .liftBind (.inl k) cont, hq => do
    let c ← ProbComp.unifFin k
    nonadaptivizePlan 1 (cont c) ((IsCostBounded.liftBind_iff.mp hq).2 c)
  | 1, .liftBind (.inr j) cont, hq => do
    let f ← ProbComp.sampleEach fun a =>
      stripQueries (cont a) ((IsCostBounded.liftBind_iff.mp hq).2 a)
    pure ⟨fun _ => some j, fun vals => match vals 0 with | some σ => f σ | none => false⟩
  | q + 2, .pure b, _ => do
    let out ← attenuate (Γ := Γ) (q + 1) b
    pure ⟨fun _ => none, fun _ => out⟩
  | q + 2, .liftBind (.inl k) cont, hq => do
    let c ← ProbComp.unifFin k
    nonadaptivizePlan (q + 2) (cont c) ((IsCostBounded.liftBind_iff.mp hq).2 c)
  | q + 2, .liftBind (.inr j) cont, hq => do
    let guess ← ProbComp.uniform Γ
    let u ← ProbComp.uniform Bool
    let rest ← nonadaptivizePlan (q + 1) (cont guess)
      ((IsCostBounded.liftBind_iff.mp hq).2 guess)
    pure ⟨Fin.cons (some j) rest.queries,
      fun vals => if vals 0 = some guess then rest.decide (Fin.tail vals) else u⟩

/-- The non-adaptive decoder program obtained from an adaptive `q`-query program by guessing the
first `q - 1` answers. -/
@[expose] noncomputable def nonadaptivize [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] (q : ℕ)
    (prog : ProbOracleComp (fun _ : P => Γ) Bool) (hq : prog.IsQueryBounded q) :
    ProbOracleComp (fun _ : P => Γ) Bool :=
  nonadaptivePlan (nonadaptivizePlan q prog hq)

/-- **Exact output law of the adaptive-to-non-adaptive reduction**: `nonadaptivize` scales the
deviation of every output probability from `1 / 2` by `|Γ| ^ -(q - 1)`. In particular, `q ≤ 1`
incurs no loss. -/
theorem toReal_decodeLaw_nonadaptivize [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {q : ℕ} {prog : ProbOracleComp (fun _ : P => Γ) Bool} (hq : prog.IsQueryBounded q)
    (y : P → Γ) (b : Bool) :
    (decodeLaw (nonadaptivize q prog hq) y b).toReal =
      1 / 2 + ((decodeLaw prog y b).toReal - 1 / 2) / (Fintype.card Γ : ℝ) ^ (q - 1) := by
  rcases q with _ | q
  · simp only [nonadaptivize, decodeLaw_nonadaptivePlan, nonadaptivizePlan, ProbComp.eval_bind,
      PMF.map_bind, ProbComp.eval_pure, PMF.pure_map, NonadaptivePlan.eval, PMF.bind_pure,
      eval_stripQueries _ hq y, Nat.zero_sub, pow_zero, div_one, add_sub_cancel]
  induction prog generalizing q with
  | pure b₀ =>
    cases q with
    | zero => simp [nonadaptivize, decodeLaw_nonadaptivePlan, nonadaptivizePlan,
        NonadaptivePlan.eval]
    | succ q =>
      simp only [nonadaptivize, decodeLaw_nonadaptivePlan, nonadaptivizePlan, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, NonadaptivePlan.eval, PMF.bind_pure,
        Nat.add_sub_cancel, toReal_eval_attenuate]
      rw [show decodeLaw (.pure b₀) y = PMF.pure b₀ from decodeLaw_pure y b₀]
  | liftBind q' cont ih =>
    cases q' with
    | inl k =>
      have hcoin : decodeLaw (nonadaptivize (q + 1) (.liftBind (.inl k) cont) hq) y =
          (ProbComp.unifOracle k).bind fun c => decodeLaw
            (nonadaptivize (q + 1) (cont c) ((IsCostBounded.liftBind_iff.mp hq).2 c)) y := by
        cases q <;> simp only [nonadaptivize, decodeLaw_nonadaptivePlan, nonadaptivizePlan,
          ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.map_bind] <;> rfl
      rw [hcoin]
      change _ = _ + ((decodeLaw (OracleComp.query (.inl k) >>= cont) y b).toReal - _) / _
      rw [decodeLaw_bind, decodeLaw_query_inl, PMF.bind_apply_toReal, PMF.bind_apply_toReal]
      simp_rw [fun c => ih c q ((IsCostBounded.liftBind_iff.mp hq).2 c)]
      simp only [← PMF.expect.eq_1, div_eq_mul_inv, PMF.expect_add, PMF.expect_mul_const,
        PMF.expect_sub, PMF.expect_const]
    | inr j =>
      have hprog : decodeLaw (.liftBind (.inr j) cont) y = decodeLaw (cont (y j)) y := by
        change decodeLaw (OracleComp.query (.inr j) >>= cont) y = _
        rw [decodeLaw_bind, decodeLaw_query_inr, PMF.pure_bind]
      rw [hprog]
      cases q with
      | zero =>
        have hlaw : decodeLaw (nonadaptivize 1 (.liftBind (.inr j) cont) hq) y =
            decodeLaw (cont (y j)) y := by
          rw [nonadaptivize, decodeLaw_nonadaptivePlan, nonadaptivizePlan, ProbComp.eval_bind,
            ProbComp.eval_sampleEach, PMF.map_bind]
          simp only [ProbComp.eval_pure, PMF.pure_map, NonadaptivePlan.eval]
          exact (PMF.pi_map_eval _ (y j)).trans (eval_stripQueries (cont (y j)) _ y)
        rw [hlaw, Nat.sub_self, pow_zero, div_one, add_sub_cancel]
      | succ q =>
        have hcont := (IsCostBounded.liftBind_iff.mp hq).2 (y j)
        have hlaw : decodeLaw (nonadaptivize (q + 2) (.liftBind (.inr j) cont) hq) y =
            (PMF.uniformOfFintype Γ).bind fun guess =>
              if guess = y j then decodeLaw (nonadaptivize (q + 1) (cont (y j)) hcont) y
              else PMF.uniformOfFintype Bool := by
          rw [nonadaptivize, decodeLaw_nonadaptivePlan, nonadaptivizePlan, ProbComp.eval_bind,
            ProbComp.eval_uniform, PMF.map_bind]
          refine congrArg _ (funext fun guess => ?_)
          rw [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind]
          simp only [ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_pure, PMF.pure_map]
          rcases eq_or_ne guess (y j) with rfl | hgy
          · simp [nonadaptivize, decodeLaw_nonadaptivePlan, NonadaptivePlan.eval, Fin.tail_def,
              PMF.map, Function.comp_def]
          · simp [NonadaptivePlan.eval, hgy, Ne.symm hgy]
        rw [hlaw, toReal_uniformGuess, ih (y j) q hcont, Nat.add_sub_cancel, Nat.add_sub_cancel,
          add_sub_cancel_left, div_div, pow_succ]

/-- **Adaptive-to-non-adaptive reduction for local decoders** [Yekhanin2012]: every `(q, δ, ε)`
local decoder (adaptive or not) yields a non-adaptive `(q, δ, ε / |Γ| ^ (q - 1))` local decoder. -/
theorem IsLocalDecoder.nonadaptivize [Fintype P] [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (ι → Bool) → P → Γ} {q : ℕ} {δ ε : ℝ} {A : LocalDecoder ι P Γ}
    (hA : IsLocalDecoder C q δ ε A) :
    IsLocalDecoder C q δ (ε / (Fintype.card Γ : ℝ) ^ (q - 1))
      fun i => Code.nonadaptivize q (A i) (hA.isQueryBounded i) where
  isQueryBounded i := isQueryBounded_nonadaptivePlan _
  correct x y i hy := by
    rw [toReal_decodeLaw_nonadaptivize]
    linarith [div_le_div_of_nonneg_right (le_sub_iff_add_le'.mpr (hA.correct x y i hy))
      (pow_nonneg (Nat.cast_nonneg (Fintype.card Γ)) (q - 1))]

/-- Masking the heavy positions of a non-adaptive local decoder produces an explicit non-adaptive
`(q, q / δ, ε)` smooth decoder with no loss in advantage [KatzTrevisan2000, Theorem 1]. -/
theorem isSmoothDecoder_mask_nonadaptivePlan [Fintype P] [DecidableEq P] [DecidableEq Γ]
    {C : (ι → Bool) → P → Γ} {q : ℕ} {δ ε : ℝ}
    {planLaw : ι → ProbComp (NonadaptivePlan P Γ q)}
    (hA : IsLocalDecoder C q δ ε fun i => nonadaptivePlan (planLaw i))
    (hδ : 0 < δ) (z : P → Γ) :
    IsSmoothDecoder C q (q / δ) ε fun i =>
      nonadaptivePlan (NonadaptivePlan.mask
        (heavyPositions (nonadaptivePlan (planLaw i)) z (q / δ)) z <$> planLaw i) := by
  have h := isSmoothDecoder_mask_heavyPositions hA
    (fun i => isNonadaptive_nonadaptivePlan (planLaw i)) hδ z
  have htrace (i : ι) (y : P → Γ) := decodeTraceLaw_nonadaptivePlan_mask
    (heavyPositions (nonadaptivePlan (planLaw i)) z (q / δ)) z (planLaw i) y
  refine ⟨fun _ => isQueryBounded_nonadaptivePlan _, fun _ => isNonadaptive_nonadaptivePlan _,
    fun x i => ?_, fun x i j => ?_⟩
  · rw [decodeLaw_eq_of_decodeTraceLaw_eq (C x) (htrace i (C x))]
    exact h.correct x i
  · rw [expectedReads_eq_of_decodeTraceLaw_eq (htrace i (C x)) j]
    exact h.smooth x i j

/-- **Adaptive Katz–Trevisan smoothing**: every `(q, δ, ε)` local decoder (adaptive or not) over a
finite nonempty alphabet `Γ` yields an explicit non-adaptive `(q, q / δ, ε / |Γ| ^ (q - 1))` smooth
decoder, combining the adaptive-to-non-adaptive reduction [Yekhanin2012] with heavy-position
masking [KatzTrevisan2000, Theorem 1]. -/
theorem IsLocalDecoder.isSmoothDecoder_adaptive [Fintype P] [DecidableEq P] [Fintype Γ] [Nonempty Γ]
    [DecidableEq Γ] {C : (ι → Bool) → P → Γ} {q : ℕ} {δ ε : ℝ} {A : LocalDecoder ι P Γ}
    (hA : IsLocalDecoder C q δ ε A) (hδ : 0 < δ) (z : P → Γ) :
    IsSmoothDecoder C q (q / δ) (ε / (Fintype.card Γ : ℝ) ^ (q - 1)) fun i =>
      nonadaptivePlan (NonadaptivePlan.mask
        (heavyPositions (Code.nonadaptivize q (A i) (hA.isQueryBounded i)) z (q / δ)) z <$>
          nonadaptivizePlan q (A i) (hA.isQueryBounded i)) :=
  isSmoothDecoder_mask_nonadaptivePlan hA.nonadaptivize hδ z

/-- **Every locally decodable code is smooth**: an arbitrary (possibly adaptive) `(q, δ, ε)`
locally decodable code over a finite nonempty alphabet `Γ` is a `(q, q / δ, ε / |Γ| ^ (q - 1))`
smooth code. -/
theorem IsLocallyDecodable.isSmoothCode [Fintype P] [DecidableEq P] [Fintype Γ] [Nonempty Γ]
    [DecidableEq Γ] {C : (ι → Bool) → P → Γ} {q : ℕ} {δ ε : ℝ} (hC : IsLocallyDecodable C q δ ε)
    (hδ : 0 < δ) :
    IsSmoothCode C q (q / δ) (ε / (Fintype.card Γ : ℝ) ^ (q - 1)) := by
  obtain ⟨A, hA⟩ := isLocallyDecodable_iff.mp hC
  exact (hA.isSmoothDecoder_adaptive hδ (C fun _ => false)).isSmoothCode

private theorem isQueryBounded_zero_of_isEmpty [IsEmpty P] {α : Type} :
    ∀ prog : ProbOracleComp (fun _ : P => Γ) α, prog.IsQueryBounded 0
  | .pure a => .pure a 0
  | .liftBind (.inl k) cont =>
    ((IsQueryBounded.sample (ProbComp.unifFin k)).bind fun c =>
      isQueryBounded_zero_of_isEmpty (cont c)).mono (Nat.zero_add 0).le
  | .liftBind (.inr j) _ => isEmptyElim j

/-- **One-query locally decodable codes are smooth**, the case `q = 1` of
[KatzTrevisan2000, Theorem 1]: a `(1, δ, ε)` local decoder, adaptive or not, over a finite
alphabet `Γ` yields a non-adaptive `(1, 1 / δ, ε)` smooth code. -/
theorem IsLocalDecoder.isSmoothCode_of_one [Fintype P] [DecidableEq P] [Finite Γ] [DecidableEq Γ]
    {C : (ι → Bool) → P → Γ} {δ ε : ℝ} {A : LocalDecoder ι P Γ}
    (hA : IsLocalDecoder C 1 δ ε A) (hδ : 0 < δ) :
    IsSmoothCode C 1 (1 / δ) ε := by
  by_cases hP : Nonempty P
  · let := Fintype.ofFinite Γ
    have : Nonempty Γ := ⟨C (fun _ => false) hP.some⟩
    simpa only [Nat.cast_one, Nat.sub_self, pow_zero, div_one] using
      (hA.isSmoothDecoder_adaptive hδ (C fun _ => false)).isSmoothCode
  · have : IsEmpty P := not_nonempty_iff.mp hP
    have hna : ∀ i, IsNonadaptive 1 (A i) := fun i => by
      have h0 := isQueryBounded_zero_of_isEmpty (A i)
      refine ⟨hA.isQueryBounded i, (fun b => ⟨fun _ => none, fun _ => b⟩) <$> stripQueries (A i) h0,
        fun y => ?_⟩
      rw [decodeTraceLaw_stripQueries _ h0 y, decodeTraceLaw_nonadaptivePlan, ProbComp.eval_map,
        PMF.map_comp]
      rfl
    simpa only [Nat.cast_one] using hA.isSmoothCode hna hδ

end Adaptive

end Cslib.Code
