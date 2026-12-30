/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWin
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWinInst
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The win-win lemma for a machine with an output

**Lemma 10** of [Fortnow2026] is stated for any deterministic machine `M` that runs in polynomial
space and halts on every input, with the value `M (x)` as its first outcome.
`Cslib.Complexity.TwoQueries.WinWin` is the case of a machine that decides a language, which is
the case that Section 6 of the paper uses. This file derives the statement of the paper,
`Cslib.Complexity.TwoQueries.WinWinOutput`, from that case.

For the questions `i < 2 N`, where `N` bounds the length of `M (x)`, the question `2 j` asks whether
`j < |M (x)|` and the question `2 j + 1` asks for bit `j` of `M (x)`; the answers form a problem in
`PSPACE`. The algorithm runs the algorithm of `WinWin` for that problem on every question. If one
of the runs returns a gap or a hard table, it returns the first such run; otherwise every run
answered its question, and it reads `M (x)` off the answers.

## Main definitions

* `Cslib.Complexity.TwoQueries.WinWinOutput`: **Lemma 10** of [Fortnow2026] for a machine with an
  output.

## Main results

* `Cslib.Complexity.TwoQueries.winWinOutput`: **Lemma 10** of [Fortnow2026], without a hypothesis.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Polynomial
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- **Lemma 10 (the win-win lemma)** [Fortnow2026, Section 5], for a machine with an output. For
every sound proof system `E` for unsatisfiability and every function `M` computable within
polynomial space (a deterministic machine that runs in polynomial space and halts on every input)
there is `d₀` such that, for every `d ≥ d₀`, a polynomial-time algorithm with requests to `SAT`
and a polynomial `hmin` have the following property. On an instance `x`, a number `h` (in unary)
of at least `hmin (|x|)` and `ℓ` (in unary) with `h ^ d ≤ 2 ^ ℓ ≤ h ^ (2 d)` it outputs
`(false, _, M x)`, or `(true, false, u)` with `u` a gap of `E` of length at least `h`, or
`(true, true, z)` with `z` of `2 ^ ℓ` bits and no circuit of size `t` with `t ^ 4 ≤ h` having the
truth table `z`.

`WinWin` is the case of a machine that decides a language. As there, the gap has length at least
`h`, where the paper has exactly `h`. -/
def WinWinOutput : Prop :=
  ∀ E : Set Str, E ∈ NP encBits → (∀ u ∈ E, u ∉ 𝒮) →
    ∀ M : Str → Str, ComputableInPolySpace M encBits encBits →
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ (hmin : Polynomial ℕ) (alg : Str × ℕ × ℕ → Bool × Bool × Str),
        ComputableInPolyTimeWithOracle 𝒮 alg (encProd encBits (encProd encUnary encUnary))
          (encProd encBool (encProd encBool encBits)) ∧
        ∀ (x : Str) (h ℓ : ℕ), hmin.eval x.length ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
          ∀ (o₁ o₂ : Bool) (u : Str), alg (x, h, ℓ) = (o₁, o₂, u) →
            (o₁ = false → u = M x) ∧
            (o₁ = true → o₂ = false → h ≤ u.length ∧ u ∉ 𝒮 ∧ u ∉ E) ∧
            (o₁ = true → o₂ = true → u.length = 2 ^ ℓ ∧ ∀ t : ℕ, t ^ 4 ≤ h → HardTable ℓ t u)

/-- The question `i` about the output of `x`, as one string. -/
private def outQ (x : Str) (i : ℕ) : Str := encProd encBits encUnary (x, i)

/-- The decoder of the questions. -/
private def outDecoder : Decoder (encProd encBits encUnary) :=
  Decoder.pair Decoder.bits Decoder.unary

/-- The answer to the question `i` about `M x`: whether `i / 2 < |M x|` for an even `i`, and the
bit `i / 2` of `M x` for an odd `i`. -/
private def outFn (M : Str → Str) (p : Str × ℕ) : Bool :=
  if p.2 % 2 = 0 then decide (p.2 / 2 < (M p.1).length) else (M p.1).getD (p.2 / 2) false

/-- The questions with the answer `true`. -/
private def outLang (M : Str → Str) : Set Str := {w | outFn M (outDecoder.decode w) = true}

private theorem mem_outLang (M : Str → Str) (x : Str) (i : ℕ) :
    outQ x i ∈ outLang M ↔ outFn M (x, i) = true := by
  change outFn M (outDecoder.decode (encProd encBits encUnary (x, i))) = true ↔ _
  rw [outDecoder.decode_enc]

private theorem outLang_mem_PSPACE {M : Str → Str} (hM : ComputableInPolySpace M encBits encBits) :
    outLang M ∈ PSPACE encBits := by
  refine ⟨fun w => outFn M (outDecoder.decode w), ?_, fun _ => Iff.rfl⟩
  have h1 : ComputableInPolySpace (fun p : Str × ℕ => (M p.1, p)) (encProd encBits encUnary)
      (encProd encBits (encProd encBits encUnary)) :=
    (hM.comp (ComputableInPolySpace.of_polyTime (fst encBits encUnary))).prod
      ComputableInPolySpace.id'
  have h2 : ComputableInPolyTime (fun r : Str × Str × ℕ => if r.2.2 % 2 = 0 then
      decide (r.2.2 / 2 < r.1.length) else r.1.getD (r.2.2 / 2) false)
      (encProd encBits (encProd encBits encUnary)) encBool := by
    polytime
  exact ((ComputableInPolySpace.of_polyTime h2).comp h1).comp
    (ComputableInPolySpace.of_polyTime outDecoder.computableInPolyTime)

private theorem outFn_even (M : Str → Str) (x : Str) (j : ℕ) :
    outFn M (x, 2 * j) = decide (j < (M x).length) := by
  simp only [outFn, show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega, ↓reduceIte]

private theorem outFn_odd (M : Str → Str) (x : Str) (j : ℕ) :
    outFn M (x, 2 * j + 1) = (M x).getD j false := by
  simp only [outFn, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega,
    one_ne_zero, ↓reduceIte]

section Alg

variable (alg : Str × ℕ × ℕ → Bool × Bool × Str) (N : Str → ℕ)

/-- The run of `alg` on the question `i` about the output of the instance of `a = (x, h, ℓ)`. -/
private def runQ (a : Str × ℕ × ℕ) (i : ℕ) : Bool × Bool × Str := alg (outQ a.1 i, a.2.1, a.2.2)

/-- The output read off the answers `L` to the questions `i < 2 n`. -/
private def readOut (n : ℕ) (L : List Bool) : Str :=
  ((List.range n).filter fun j => L.getD (2 * j) false).map fun j => L.getD (2 * j + 1) false

/-- The first question `i < 2 n` whose run failed to answer it, or `2 n` if there is none. -/
private def failIdx (n : ℕ) (F : List Bool) : ℕ :=
  ((List.range (2 * n)).filter fun i => F.getD i false).getD 0 (2 * n)

/-- The algorithm for a machine with an output. -/
private def algFn (a : Str × ℕ × ℕ) : Bool × Bool × Str :=
  if failIdx (N a.1) ((List.range (2 * N a.1)).map fun i => (runQ alg a i).1) < 2 * N a.1 then
    runQ alg a (failIdx (N a.1) ((List.range (2 * N a.1)).map fun i => (runQ alg a i).1))
  else (false, false, readOut (N a.1) ((List.range (2 * N a.1)).map fun i => (runQ alg a i).2.1))

private theorem algFn_pt
    (halg : ComputableInPolyTimeWithOracle 𝒮 alg (encProd encBits (encProd encUnary encUnary))
      (encProd encBool (encProd encBool encBits)))
    (hN : ComputableInPolyTime N encBits encUnary) :
    ComputableInPolyTimeWithOracle 𝒮 (algFn alg N) (encProd encBits (encProd encUnary encUnary))
      (encProd encBool (encProd encBool encBits)) := by
  have hoq : ComputableInPolyTime (fun p : Str × ℕ => outQ p.1 p.2) (encProd encBits encUnary)
      encBits := .of_eq fun _ => rfl
  have hq : ComputableInPolyTime (fun p : (Str × ℕ × ℕ) × ℕ => (outQ p.1.1 p.2, p.1.2.1, p.1.2.2))
      (encProd (encProd encBits (encProd encUnary encUnary)) encUnary)
      (encProd encBits (encProd encUnary encUnary)) := by
    have := hoq
    polytime
  have hrun := halg.preprocess hq
  have hn : ComputableInPolyTime (fun a : Str × ℕ × ℕ => 2 * N a.1)
      (encProd encBits (encProd encUnary encUnary)) encUnary := by
    have := hN
    polytime
  have hF := (hrun.map (g := fun r : Bool × Bool × Str => r.1) (by polytime)).map_range hn
  have hL := (hrun.map (g := fun r : Bool × Bool × Str => r.2.1) (by polytime)).map_range hn
  have hk : ComputableInPolyTime
      (fun p : (Str × ℕ × ℕ) × (List Bool × List Bool) => (p.1, failIdx (N p.1.1) p.2.1))
      (encProd (encProd encBits (encProd encUnary encUnary)) (encProd encBits encBits))
      (encProd (encProd encBits (encProd encUnary encUnary)) encUnary) := by
    have := hN
    unfold failIdx
    polytime
  have hsel : ComputableInPolyTime
      (fun pr : ((Str × ℕ × ℕ) × (List Bool × List Bool)) × (Bool × Bool × Str) =>
        if failIdx (N pr.1.1.1) pr.1.2.1 < 2 * N pr.1.1.1 then pr.2
        else (false, false, readOut (N pr.1.1.1) pr.1.2.2))
      (encProd (encProd (encProd encBits (encProd encUnary encUnary)) (encProd encBits encBits))
        (encProd encBool (encProd encBool encBits)))
      (encProd encBool (encProd encBool encBits)) := by
    have := hN
    unfold failIdx readOut
    polytime
  exact ((hrun.preprocess hk).map_with (g := fun p r => if failIdx (N p.1.1) p.2.1 < 2 * N p.1.1
    then r else (false, false, readOut (N p.1.1) p.2.2)) hsel).comp_with (hF.prod hL)

end Alg

private theorem failIdx_spec {n : ℕ} {F : List Bool} :
    (failIdx n F < 2 * n → F.getD (failIdx n F) false = true) ∧
      (¬ failIdx n F < 2 * n → ∀ i < 2 * n, F.getD i false = false) := by
  unfold failIdx
  generalize hl : (List.range (2 * n)).filter (fun i => F.getD i false) = l
  have hmem : ∀ i, i ∈ l ↔ i < 2 * n ∧ F.getD i false = true := fun i => by
    simp [← hl, List.mem_filter]
  rcases l with _ | ⟨k, l⟩
  · refine ⟨fun h => by simp at h, fun _ i hi => ?_⟩
    by_contra hne
    exact absurd ((hmem i).2 ⟨hi, by simpa using hne⟩) (by simp)
  · have hk := (hmem k).1 (by simp)
    exact ⟨fun _ => by simpa using hk.2, fun h => absurd (by simpa using hk.1) h⟩

private theorem readOut_eq {n : ℕ} {L w : List Bool} (hwn : w.length ≤ n)
    (hlen : ∀ j < n, L.getD (2 * j) false = decide (j < w.length))
    (hval : ∀ j < w.length, L.getD (2 * j + 1) false = w.getD j false) :
    readOut n L = w := by
  unfold readOut
  have hfilter : (List.range n).filter (fun j => decide (j < w.length)) = List.range w.length := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hwn
    rw [hk, List.range_add, List.filter_append, List.filter_eq_self.2 (by simp),
      List.filter_eq_nil_iff.2 (by simp), List.append_nil]
  rw [List.filter_congr (fun j hj => hlen j (List.mem_range.1 hj)), hfilter,
    List.map_congr_left (fun j hj => hval j (List.mem_range.1 hj))]
  exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp [List.getD_eq_getElem?_getD, h₂]

/-- **Lemma 10 of [Fortnow2026]** as stated, for a machine with an output: the win-win lemma for
every sound proof system `E` in `NP` and every function `M` computable within polynomial space,
from the case `winWin` of a machine that decides a language. -/
theorem winWinOutput : WinWinOutput := by
  intro E hE hsound M hM
  obtain ⟨d₀, hd₀⟩ := winWin E hE hsound (outLang M) (outLang_mem_PSPACE hM)
  obtain ⟨c, e, hce⟩ := hM.polyBounded_length.exists_le
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨hmin, alg, halg, hspec⟩ := hd₀ d hd
  have hN : ComputableInPolyTime (fun x : Str => c * (x.length + 1) ^ e) encBits encUnary := by
    polytime
  refine ⟨hmin.comp (2 * X + 1 + 2 * (C c * (X + 1) ^ e)), algFn alg _, algFn_pt alg _ halg hN,
    fun x h ℓ h1 h2 h3 o₁ o₂ u hO => ?_⟩
  set n := c * (x.length + 1) ^ e with hn
  have hMn : (M x).length ≤ n := by simpa [hn] using hce x
  have hq : ∀ i < 2 * n, ∀ p₁ p₂ v, alg (outQ x i, h, ℓ) = (p₁, p₂, v) →
      (p₁ = false → (p₂ = true ↔ outFn M (x, i) = true)) ∧
      (p₁ = true → p₂ = false → h ≤ v.length ∧ v ∉ 𝒮 ∧ v ∉ E) ∧
      (p₁ = true → p₂ = true → v.length = 2 ^ ℓ ∧ ∀ t : ℕ, t ^ 4 ≤ h → HardTable ℓ t v) := by
    intro i hi p₁ p₂ v hr
    have hlen : (outQ x i).length = 2 * x.length + 1 + i := by
      unfold outQ
      enc_len
    have h1' : hmin.eval (2 * x.length + 1 + 2 * n) ≤ h := by simpa [eval_comp, hn] using h1
    have hb : hmin.eval (outQ x i).length ≤ h :=
      le_trans (eval_mono (p := hmin) (by omega)) h1'
    obtain ⟨r1, r2, r3⟩ := hspec (outQ x i) h ℓ hb h2 h3 p₁ p₂ v hr
    exact ⟨fun hp => (r1 hp).trans (mem_outLang M x i), r2, r3⟩
  obtain ⟨hfail, hok⟩ := failIdx_spec (n := n)
    (F := (List.range (2 * n)).map fun i => (runQ alg (x, h, ℓ) i).1)
  simp only [algFn, ← hn] at hO
  split_ifs at hO with hk
  · have hr : alg (outQ x _, h, ℓ) = (o₁, o₂, u) := hO
    have ho1 : o₁ = true := by
      have h0 := hfail hk
      rw [List.getD_map_range _ _ hk, hO] at h0
      exact h0
    obtain ⟨-, r2, r3⟩ := hq _ hk _ _ _ hr
    exact ⟨fun h0 => by simp [ho1] at h0, r2, r3⟩
  · simp only [Prod.mk.injEq] at hO
    obtain ⟨rfl, rfl, rfl⟩ := hO
    refine ⟨fun _ => ?_, fun h0 => by simp at h0, fun h0 => by simp at h0⟩
    have hans : ∀ i < 2 * n, ((List.range (2 * n)).map fun i => (runQ alg (x, h, ℓ) i).2.1).getD i
        false = outFn M (x, i) := fun i hi => by
      have h0 := hok hk i hi
      rw [List.getD_map_range _ _ hi] at h0 ⊢
      obtain ⟨r1, -, -⟩ := hq i hi (runQ alg (x, h, ℓ) i).1 (runQ alg (x, h, ℓ) i).2.1
        (runQ alg (x, h, ℓ) i).2.2 rfl
      exact Bool.eq_iff_iff.2 (r1 h0)
    exact readOut_eq hMn (fun j hj => by rw [hans (2 * j) (by omega), outFn_even])
      (fun j hj => by rw [hans (2 * j + 1) (by omega), outFn_odd])

end Cslib.Complexity.TwoQueries
