/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.SigmaTwoCollapse
public import CslibFrontier.Computability.Complexity.Classes.S2P
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.AccSem
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProgArith
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProgNum
import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Inclusion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

/-!
# The win-win lemma

**Lemma 10** of [Fortnow2026]: for a sound proof system `E` in `NP` and a problem `A` in `PSPACE`,
the checking program of [Fortnow2026, Section 5] has the data of
`Cslib.Complexity.TwoQueries.WinWinCore` for every large enough `d`, so that
`Cslib.Complexity.TwoQueries.winWin_of_core` gives the lemma.

## Main results

* `Cslib.Complexity.TwoQueries.winWin`: **Lemma 10** of [Fortnow2026], without a hypothesis.
* `Cslib.Complexity.TwoQueries.PH_eq_PNPOne_of_twoQueryHypothesis`: **Theorem 1** of [Fortnow2026],
  `PH = P^{NP[1]}` from `P^{NP[2]} ⊆ P^{NP[1]}`, conditional only on Theorems 2 and 3 of the paper,
  which the paper takes from published work.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

local notation "𝒮" => (encCNF '' SAT : Set Str)

variable {E A : Set Str}

/-- The ingredients of the checking program exist for a proof system in `NP` and a problem in
`PSPACE`. -/
private theorem nonempty_pingr (hE : E ∈ NP encBits) (hA : A ∈ PSPACE encBits) :
    Nonempty (PIngr E A) := by
  obtain ⟨K⟩ := nonempty_tabData
  obtain ⟨C⟩ := ConfigChain.of_mem_PSPACE hA
  obtain ⟨p, V, hV, hVE⟩ := Cslib.Complexity.mem_NP.1 hE
  obtain ⟨req, hreq, hlen, hiff⟩ := exists_tabReq K
  exact ⟨⟨K, C, p, V, hV, fun a => hVE a, req, hreq, hlen, hiff⟩⟩

/-- A polynomial that bounds the length of the certificates of the circuits. -/
private noncomputable def cPoly (σ : ℕ) : Polynomial ℕ :=
  (Polynomial.X + 2) + ((Polynomial.C σ + Polynomial.X) + (Polynomial.X + 2)) +
    (Polynomial.X + 2) * (3 + 2 * ((Polynomial.C σ + Polynomial.X) + (Polynomial.X + 2)))

private theorem eval_cPoly (σ n : ℕ) : (cPoly σ).eval n = certLength (σ + n) (n + 2) := by
  simp [cPoly, certLength]

/-- A polynomial that bounds the length of the accepting runs. -/
private noncomputable def aPoly (μ d : ℕ) : Polynomial ℕ :=
  2 * Polynomial.X + 1 + Polynomial.X ^ μ + Polynomial.X ^ (2 * d)

private theorem eval_aPoly (μ d n : ℕ) : (aPoly μ d).eval n = 2 * n + 1 + n ^ μ + n ^ (2 * d) := by
  simp [aPoly]

/-- **The data of the win-win algorithm for every large `d`** [Fortnow2026, Section 5]: for a sound
proof system `E` in `NP` and a problem `A` in `PSPACE`. -/
private theorem exists_core (hE : E ∈ NP encBits) (hsound : ∀ u ∈ E, u ∉ 𝒮)
    (hA : A ∈ PSPACE encBits) :
    ∃ d₀ : ℕ, ∀ d, d₀ ≤ d → Nonempty (WinWinCore E A d) := by
  obtain ⟨I⟩ := nonempty_pingr hE hA
  obtain ⟨P⟩ := nonempty_progCode I
  obtain ⟨μ, d₀, N, hμ, hpn⟩ := exists_pnum I P
  obtain ⟨Pw, hPw⟩ := exists_polynomial_eval_length_le I.C.width_polyTime Polynomial.X
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨N', hN'⟩ := hpn d hd
  obtain ⟨N₂, hN₂⟩ := exists_ell_lt d
  let Z : WCtx E A := ⟨I, P, μ, d, aPoly μ d, cPoly (I.K.S + 5)⟩
  have gate : ∀ (x : Str) (h ℓ : ℕ), (Polynomial.X + Pw + Polynomial.C (N + N' + N₂)).eval
      x.length ≤ h → h ^ d ≤ 2 ^ ℓ → 2 ^ ℓ ≤ h ^ (2 * d) →
      PNum I P (h ^ μ) x h ℓ ∧
      2 * I.C.width x + 1 + h ^ μ + 2 ^ ℓ ≤ (aPoly μ d).eval (dataStr x h ℓ).length ∧
      ℓ < h ∧ h ≤ (dataStr x h ℓ).length := by
    intro x h ℓ h1 h2 h3
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h1
    have hw : I.C.width x ≤ Pw.eval x.length := by simpa using hPw x
    have hxh : x.length ≤ h := by omega
    have hwh : I.C.width x ≤ h := by omega
    have hℓ : ℓ < h := hN₂ h (by omega) ℓ h3
    have hn := hN' x h ℓ (by omega) hxh hwh h2 h3
    have hu : h ≤ (dataStr x h ℓ).length := by
      rw [length_dataStr]
      omega
    refine ⟨hn, ?_, hℓ, hu⟩
    rw [eval_aPoly]
    have h5 : h ^ μ ≤ (dataStr x h ℓ).length ^ μ := Nat.pow_le_pow_left hu μ
    have h6 : 2 ^ ℓ ≤ (dataStr x h ℓ).length ^ (2 * d) :=
      h3.trans (Nat.pow_le_pow_left hu _)
    omega
  have hcl : ∀ (x : Str) (h ℓ : ℕ) (y : Str), ℓ < h → h ≤ (dataStr x h ℓ).length →
      I.certLen h ℓ ≤ Z.cLen.eval (pairStr (dataStr x h ℓ) y).length := by
    intro x h ℓ y hℓ hu
    rw [WCtx.length_pairStr]
    change I.certLen h ℓ ≤ (cPoly (I.K.S + 5)).eval _
    rw [eval_cPoly]
    exact certLen_le I hℓ (by omega)
  refine ⟨{
    hmin := Polynomial.X + Pw + Polynomial.C (N + N' + N₂)
    Acc := {p | Z.accFn p = true}
    accLen := Z.aLen
    acc_P := ⟨Z.accFn, Z.accFn_pt, fun _ => Iff.rfl⟩
    acc_len := fun u y hy => Z.accFn_length hy
    rank := Z.rankFn
    rank_anti := fun u y y' h => Z.rankFn_anti h
    top := Z.topFn
    fin := Z.finFn
    circ := {p | Z.circFn p = true}
    cLen := Z.cLen
    circ_P := ⟨Z.circFn, Z.circFn_pt, fun _ => Iff.rfl⟩
    circ_len := fun v c hc => Z.circFn_length hc
    table := Z.tableFn
    gap := Z.gapFn
    top_pt := Z.topFn_pt
    fin_pt := Z.finFn_pt
    table_pt := Z.tableFn_pt
    gap_pt := Z.gapFn_pt
    exists_acc := fun x h ℓ h1 h2 h3 => by
      obtain ⟨hn, hroom, -, -⟩ := gate x h ℓ h1 h2 h3
      exact Z.exists_acc hn hroom
    fin_iff := fun x h ℓ y h1 h2 h3 hy htop => by
      obtain ⟨hn, -, -, -⟩ := gate x h ℓ h1 h2 h3
      exact Z.finFn_iff hsound hn hy htop
    hard := fun x h ℓ y h1 h2 h3 hy htop hno => by
      obtain ⟨hn, -, hℓ, hu⟩ := gate x h ℓ h1 h2 h3
      exact Z.hard_of_no_circ hn hy h3 (hcl x h ℓ y hℓ hu) hno
    gap_spec := fun x h ℓ y c h1 h2 h3 hy htop hc => Z.gapFn_spec h3 hc
    gap_max := fun x h ℓ y c h1 h2 h3 hy htop hc hg => by
      obtain ⟨hn, hroom, -, -⟩ := gate x h ℓ h1 h2 h3
      exact Z.exists_run_succ hsound hn h3 hroom hy htop hc hg }⟩

/-- **Lemma 10 of [Fortnow2026]**: the win-win lemma. For a sound proof system `E` in `NP` and a
problem `A` in `PSPACE`, for every large `d` there is a polynomial-time algorithm with an oracle
for `SAT` that, on `x`, `h` and `ℓ` with `h ^ d ≤ 2 ^ ℓ ≤ h ^ (2 d)`, either decides `A` at `x`,
or finds a formula of length at least `h` that is not satisfiable and has no proof in `E`, or finds
a hard truth table. -/
theorem winWin : WinWin :=
  winWin_of_core fun _ hE hsound _ hA => exists_core hE hsound hA

/-- **Theorem 1 of [Fortnow2026]: if `P^{NP[1]} = P^{NP[2]}`, then `PH = P^{NP[1]}`.** The
hypothesis `H` is the inclusion `P^{NP[2]} ⊆ P^{NP[1]}`; the other one always holds.

The theorem is conditional on the parts of two results, cited by the paper from published work, that
are not in the library: two parts of Theorem 2, used as the implications `HBF`
(`P^{NP} ⊆ P^{NP[1]}`, Buhrman and Fortnow) and `HS` (`Σ₂ ⊆ S₂P`, Fortnow, Pavan and Sengupta) from
the two-queries hypothesis, and Theorem 3 (`HardTablePRG`). The third part of Theorem 2,
`S₂P ⊆ ZPP^{NP}`, is Cai's theorem [Cai2007], `S2P_subset_ZPPNP` in the library. Lemma 10, the
win-win lemma, is proved (`winWin`). -/
theorem PH_eq_PNPOne_of_twoQueryHypothesis (HBF : TwoQueryHypothesis → PNPCollapse)
    (HS : TwoQueryHypothesis → SigmaP 2 encBits ⊆ S2P encBits) (HG : HardTablePRG)
    (H : TwoQueryHypothesis) : PH encBits = PWithOracleQueries 𝒮 (fun _ => 1) encBits :=
  PH_eq_PNPOne_of_pnpCollapse_of_winWin (HBF H) ((HS H).trans (S2P_subset_ZPPNP encBits)) winWin HG

end Cslib.Complexity.TwoQueries
