/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProgRun

/-!
# The semantics of the checking program

[Fortnow2026, Section 5.3, Claim 11]. The checking program
`Cslib.Complexity.TwoQueries.Pfun` accepts exactly the data that make a step of the computation
follow from the previous one by a proof of the proof system. This file shows what that means for
the proof system `E` and the problem `A`, given the bounds of the run of the checking program
(`Cslib.Complexity.TwoQueries.PRun`), and, for the steps of the search, the further numeric facts
about the sizes of the data (`Cslib.Complexity.TwoQueries.PNum`):

* `Cslib.Complexity.TwoQueries.rep_of_Pfun` (**Claim 11**): if `E` is sound, accepted data
  with the number `i` of a step have a code `c` of the `i`th configuration.
* `Cslib.Complexity.TwoQueries.exists_table_of_Pfun`: accepted data have an accepting tableau for
  the same fixed data and a free part of the same length, with the free part existentially
  quantified (it is not the free part of the accepted data): a table, the values of the wires of
  the tableau. It needs the bounds of the run and that the labels fit the table.
* `Cslib.Complexity.TwoQueries.Pfun_of_start`, `Cslib.Complexity.TwoQueries.Pfun_of_step`: the data
  of the first step are accepted, and so are the data of a step that follows an accepted step by a
  proof in `E` of the request of a certificate.
* `Cslib.Complexity.TwoQueries.exists_cert_of_table_Pfun`: a table that is the truth table of a
  small circuit gives a certificate of a circuit without satisfying clause number; it needs only the
  program bytes and that the labels fit the table.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.BitString (binaryValue)

open Cslib.Logic.PL Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Complexity.Diagonal

local notation "𝒮" => (encCNF '' SAT : Set Str)

variable {E A : Set Str} (I : PIngr E A)

/-- **The bounds of the run of the checking program** for free parts of length `m`: the machine of
the program finishes within the clock, and the tableau is as long as the data and has enough time
for the simulation. -/
structure PRun (P : ProgCode I) (m : ℕ) (x : Str) (h ℓ : ℕ) : Prop where
  /-- The machine of the program finishes within the clock. -/
  clock : ∀ s ib c π : Str, s.length = ℓ / 16 → ib.length = I.C.width x + 1 →
    c.length = I.C.width x → π.length = m →
    P.T (pinEnc ⟨s, ⟨P.e, x, h, ℓ, ib, c⟩, π⟩).length ≤ 2 ^ s.length
  /-- The tableau is as long as the data. -/
  tabN : ∀ s ib c : Str, s.length = ℓ / 16 → ib.length = I.C.width x + 1 →
    c.length = I.C.width x →
    tabN (PDat.tabArg ⟨P.e, x, h, ℓ, ib, c⟩ s m) < 2 * tabT (PDat.tabArg ⟨P.e, x, h, ℓ, ib, c⟩ s m)
  /-- The tableau has enough time for the simulation. -/
  tabT : ∀ s ib c : Str, s.length = ℓ / 16 → ib.length = I.C.width x + 1 →
    c.length = I.C.width x →
    I.K.C * (((P.e.length + 1) ^ I.K.D + s.length +
      ((vOf ⟨P.e, x, h, ℓ, ib, c⟩).length + m) + 1) ^ 4 * (2 ^ s.length) ^ 2 + 1) ≤
      tabT (PDat.tabArg ⟨P.e, x, h, ℓ, ib, c⟩ s m)

/-- **The numeric facts about the sizes of the data of the checking program**: the bounds of the
run; the free part of length `m` has room for the code of the previous configuration, its number, a
certificate, and a witness of the proof system; and the labels fit the table. The successor step of
the search needs all of them. -/
structure PNum (P : ProgCode I) (m : ℕ) (x : Str) (h ℓ : ℕ) : Prop extends PRun I P m x h ℓ where
  /-- The free part has room for a whole successor proof. -/
  room : ∀ s ibp cm cert : Str, s.length = ℓ / 16 → ibp.length = I.C.width x + 1 →
    cm.length = I.C.width x → cert.length = I.certLen h ℓ →
    I.C.width x + (I.C.width x + 1) + I.certLen h ℓ +
      I.pE.eval (I.req ⟨PDat.tabArg ⟨P.e, x, h, ℓ, ibp, cm⟩ s m, cert, h + 2, h⟩).length ≤ m
  /-- The labels of the decoder fit the table. -/
  rr : I.rr ℓ ≤ ℓ

variable {I}

theorem Pfun_iff (s e x : Str) (h ℓ : ℕ) (ib c π : Str) :
    Pfun I ⟨s, ⟨e, x, h, ℓ, ib, c⟩, π⟩ = true ↔
      s.length = ℓ / 16 ∧ ib.length = I.C.width x + 1 ∧ c.length = I.C.width x ∧
        binaryValue ib ≤ 2 ^ I.C.width x ∧
        (binaryValue ib = 0 → c = I.C.start x) ∧
        (binaryValue ib ≠ 0 → I.stepOk ⟨s, ⟨e, x, h, ℓ, ib, c⟩, π⟩ = true) := by
  by_cases h0 : binaryValue ib = 0
  · simp only [Pfun, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ne_eq,
      not_true_eq_false, false_implies, and_true]
    simp only [PIngr.wd, zero_le, and_true]
    tauto
  · simp only [Pfun, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ne_eq,
      not_false_eq_true, forall_const]
    simp only [PIngr.wd]
    tauto

/-- The argument of the tableau of the previous step is built from the free part. -/
private theorem stepReq_eq (s e x : Str) (h ℓ : ℕ) (ib c π : Str) :
    I.stepReq ⟨s, ⟨e, x, h, ℓ, ib, c⟩, π⟩ =
      I.req ⟨PDat.tabArg ⟨e, x, h, ℓ, pIbp (I.C.width x) π, pCm (I.C.width x) π⟩ s π.length,
        pCert (I.C.width x) (I.certLen h ℓ) π, h + 2, h⟩ := rfl

private theorem stepOk_iff (s e x : Str) (h ℓ : ℕ) (ib c π : Str) :
    I.stepOk ⟨s, ⟨e, x, h, ℓ, ib, c⟩, π⟩ = true ↔
      I.C.edge (x, pCm (I.C.width x) π, c) = true ∧
      binaryValue ib = binaryValue (pIbp (I.C.width x) π) + 1 ∧
      (pIbp (I.C.width x) π).length = I.C.width x + 1 ∧
      I.pE.eval (I.stepReq ⟨s, ⟨e, x, h, ℓ, ib, c⟩, π⟩).length ≤
        (pSlot (I.C.width x) (I.certLen h ℓ) π).length ∧
      I.VE (I.stepReq ⟨s, ⟨e, x, h, ℓ, ib, c⟩, π⟩,
        (pSlot (I.C.width x) (I.certLen h ℓ) π).take
          (I.pE.eval (I.stepReq ⟨s, ⟨e, x, h, ℓ, ib, c⟩, π⟩).length)) = true := by
  simp only [PIngr.stepOk, PIngr.stepEdge, PIngr.stepVer, Bool.and_eq_true, decide_eq_true_eq]
  simp only [PIngr.cmP, PIngr.ibpP, PIngr.slotP, PIngr.wd]
  tauto

/-- The checked length of the number of the previous step leaves room for the whole code of the
previous configuration before it. -/
private theorem length_pCm {w : ℕ} {π : Str} (h : (pIbp w π).length = w + 1) :
    (pCm w π).length = w := by
  simp only [pIbp, pCm, List.length_take, List.length_drop] at h ⊢
  omega

/-- **Claim 11** [Fortnow2026, Section 5.3]: if `E` is sound, the data accepted by the checking
program with the number `i` of a step have a code of the `i`th configuration. It needs only the
bounds of the run. -/
theorem rep_of_Pfun (hE : ∀ u ∈ E, u ∉ 𝒮) (P : ProgCode I) {m : ℕ} {x : Str} {h ℓ : ℕ}
    (hn : PRun I P m x h ℓ) :
    ∀ i : ℕ, ∀ s ib c π : Str, π.length = m → binaryValue ib = i →
      Pfun I ⟨s, ⟨P.e, x, h, ℓ, ib, c⟩, π⟩ = true → I.C.rep x i c := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro s ib c π hπ hi hP
  obtain ⟨hs, hib, hc, hle, h0, hstep⟩ := (Pfun_iff s P.e x h ℓ ib c π).1 hP
  by_cases hz : binaryValue ib = 0
  · have := h0 hz
    rw [← hi, hz, this]
    exact I.C.rep_start x
  · obtain ⟨hedge, hidx, hibl, hVEle, hVE⟩ := (stepOk_iff s P.e x h ℓ ib c π).1 (hstep hz)
    have hcml : (pCm (I.C.width x) π).length = I.C.width x := length_pCm hibl
    set ibp := pIbp (I.C.width x) π with hibp
    set cm := pCm (I.C.width x) π with hcm
    rw [stepReq_eq] at hVEle hVE
    have hmemE : I.req ⟨PDat.tabArg ⟨P.e, x, h, ℓ, ibp, cm⟩ s π.length,
        pCert (I.C.width x) (I.certLen h ℓ) π, h + 2, h⟩ ∈ E := by
      exact (I.VE_iff _).2 ⟨_, List.length_take_of_le hVEle, hVE⟩
    have hnot := hE _ hmemE
    rw [I.req_iff] at hnot
    have hsat := tabSat_of_not_mem I.K (a := PDat.tabArg ⟨P.e, x, h, ℓ, ibp, cm⟩ s π.length)
      (by subst hπ; exact hn.tabN s ibp cm hs hibl hcml)
      (by subst hπ; exact hn.tabT s ibp cm hs hibl hcml) hnot
    obtain ⟨π', hπ', hacc⟩ := hsat
    have hclock := hn.clock s ibp cm π' hs hibl hcml (by rw [hπ', ← hπ]; rfl)
    have hP' : Pfun I ⟨s, ⟨P.e, x, h, ℓ, ibp, cm⟩, π'⟩ = true :=
      (P.spec s _ π' (by simpa [hs] using hclock)).1 hacc
    have hlt : binaryValue ibp < i := by omega
    have hrep := ih _ hlt s ibp cm π' (by rw [hπ', ← hπ]; rfl) rfl hP'
    rw [← hi, hidx]
    exact I.C.rep_edge hrep hedge

private theorem pCm_append {w : ℕ} {cm R : Str} (h : cm.length = w) : pCm w (cm ++ R) = cm :=
  List.take_left' h

private theorem pIbp_append {w : ℕ} {cm ibp R : Str} (h1 : cm.length = w)
    (h2 : ibp.length = w + 1) :
    pIbp w (cm ++ (ibp ++ R)) = ibp := by
  simp only [pIbp, List.drop_left' h1, List.take_left' h2]

private theorem pCert_append {w cl : ℕ} {cm ibp cert R : Str} (h1 : cm.length = w)
    (h2 : ibp.length = w + 1) (h3 : cert.length = cl) :
    pCert w cl (cm ++ (ibp ++ (cert ++ R))) = cert := by
  have : List.drop (w + (w + 1)) (cm ++ (ibp ++ (cert ++ R))) = cert ++ R := by
    rw [← List.drop_drop, List.drop_left' h1, List.drop_left' h2]
  simp only [pCert, this, List.take_left' h3]

private theorem pSlot_append {w cl : ℕ} {cm ibp cert R : Str} (h1 : cm.length = w)
    (h2 : ibp.length = w + 1) (h3 : cert.length = cl) :
    pSlot w cl (cm ++ (ibp ++ (cert ++ R))) = R := by
  have : List.drop (w + (w + 1)) (cm ++ (ibp ++ (cert ++ R))) = cert ++ R := by
    rw [← List.drop_drop, List.drop_left' h1, List.drop_left' h2]
  rw [pSlot, ← List.drop_drop, this, List.drop_left' h3]

/-- The first step: any free part is accepted when the code is that of the first configuration. -/
theorem Pfun_of_start {s ib : Str} {e x : Str} {h ℓ : ℕ} {π : Str} (hs : s.length = ℓ / 16)
    (hib : ib.length = I.C.width x + 1) (hz : binaryValue ib = 0) :
    Pfun I ⟨s, ⟨e, x, h, ℓ, ib, I.C.start x⟩, π⟩ = true := by
  rw [Pfun_iff]
  refine ⟨hs, hib, I.C.length_rep (I.C.rep_start x), by rw [hz]; exact Nat.zero_le _, fun _ => rfl,
    fun h => absurd hz h⟩

/-- **A next step**: the code of the previous configuration, its number, a certificate and a
witness of the proof of the request make the data of the next step accepted. -/
theorem Pfun_of_step {s ib ibp c cm cert wit fill : Str} {e x : Str} {h ℓ : ℕ}
    (hs : s.length = ℓ / 16) (hib : ib.length = I.C.width x + 1)
    (hibp : ibp.length = I.C.width x + 1) (hc : c.length = I.C.width x)
    (hcm : cm.length = I.C.width x) (hcert : cert.length = I.certLen h ℓ)
    (hle : binaryValue ib ≤ 2 ^ I.C.width x) (hidx : binaryValue ib = binaryValue ibp + 1)
    (hedge : I.C.edge (x, cm, c) = true)
    (hwit : wit.length = I.pE.eval (I.req ⟨PDat.tabArg ⟨e, x, h, ℓ, ibp, cm⟩ s
      (cm ++ (ibp ++ (cert ++ (wit ++ fill)))).length, cert, h + 2, h⟩).length)
    (hVE : I.VE (I.req ⟨PDat.tabArg ⟨e, x, h, ℓ, ibp, cm⟩ s
      (cm ++ (ibp ++ (cert ++ (wit ++ fill)))).length, cert, h + 2, h⟩, wit) = true) :
    Pfun I ⟨s, ⟨e, x, h, ℓ, ib, c⟩, cm ++ (ibp ++ (cert ++ (wit ++ fill)))⟩ = true := by
  rw [Pfun_iff]
  refine ⟨hs, hib, hc, hle, fun h0 => by omega, fun _ => ?_⟩
  rw [stepOk_iff, stepReq_eq, pCm_append hcm, pIbp_append hcm hibp,
    pCert_append hcm hibp hcert, pSlot_append hcm hibp hcert]
  refine ⟨hedge, hidx, hibp, ?_, ?_⟩
  · rw [← hwit]
    simp
  · rwa [List.take_left' hwit]

private theorem r_tabArg (e s x : Str) (h ℓ : ℕ) (ib c : Str) (m : ℕ) :
    I.K.r (PDat.tabArg ⟨e, x, h, ℓ, ib, c⟩ s m) = I.rr ℓ := by
  rw [I.K.r_eq]
  rfl

/-- **Accepted data have a table**: if the data of the checking program with a free part of length
`m` are accepted, the tableau for the same clock marker and fixed part and a free part of length `m`
has a table of the values of its wires that satisfies the clauses of the tableau. The free part that
the table encodes is some free part of length `m` that the machine accepts, not necessarily the
free part `π` of the accepted data: the proof goes through the satisfiability of the tableau, which
forgets `π`. It needs the bounds of the run and that the labels fit the table. -/
theorem exists_table_of_Pfun (P : ProgCode I) {m : ℕ} {x : Str} {h ℓ : ℕ}
    (hn : PRun I P m x h ℓ) (hrr : I.rr ℓ ≤ ℓ) {s ib c π : Str} (hπ : π.length = m)
    (hP : Pfun I ⟨s, ⟨P.e, x, h, ℓ, ib, c⟩, π⟩ = true) :
    ∃ z : Str, z.length = 2 ^ ℓ ∧
      tabZOk I.K ⟨PDat.tabArg ⟨P.e, x, h, ℓ, ib, c⟩ s m, ℓ, z⟩ = true := by
  obtain ⟨hs, hib, hc, -⟩ := (Pfun_iff s P.e x h ℓ ib c π).1 hP
  have hlazy := (P.spec s ⟨P.e, x, h, ℓ, ib, c⟩ π (hn.clock s ib c π hs hib hc hπ)).2 hP
  have hsat : TabSat (PDat.tabArg ⟨P.e, x, h, ℓ, ib, c⟩ s m) := ⟨π, hπ, hlazy⟩
  have hS := (I.K.sat_iff _ (hn.tabN s ib c hs hib hc) (hn.tabT s ib c hs hib hc)).2 hsat
  have hr : I.K.r (PDat.tabArg ⟨P.e, x, h, ℓ, ib, c⟩ s m) ≤ ℓ := by
    rw [r_tabArg]
    exact hrr
  obtain ⟨z, hzl, hz⟩ := exists_table I.K hr hS
  exact ⟨z, hzl, (tabZOk_iff I.K _ ℓ z hr hzl).2 hz⟩

/-- **A small circuit for the table gives a certificate**: if the table of the tableau of the
run is the truth table of a function of circuit complexity at most `h`, then some certificate has a
circuit with no satisfying clause number. It needs only that the labels of the decoder fit the
table. -/
theorem exists_cert_of_table_Pfun {m : ℕ} {e x : Str} {h ℓ : ℕ} (hrr : I.rr ℓ ≤ ℓ)
    {s ib c z : Str} (hz : tabZOk I.K ⟨PDat.tabArg ⟨e, x, h, ℓ, ib, c⟩ s m, ℓ, z⟩ = true)
    {f : BooleanFunction ℓ} (hf : List.ofFn (truthTable ℓ f) = z)
    (hc : complexity interpretation (single f) ≤ h) :
    ∃ cert : Str, cert.length = I.certLen h ℓ ∧
      (⟨I.K.q (PDat.tabArg ⟨e, x, h, ℓ, ib, c⟩ s m), SuccinctVerifier.certificateCircuit
        (I.K.Dec (PDat.tabArg ⟨e, x, h, ℓ, ib, c⟩ s m)) (h + 2) cert⟩ :
          Σ n, Circuit signature n 1) ∉ CircuitSAT := by
  have hr : I.K.r (PDat.tabArg ⟨e, x, h, ℓ, ib, c⟩ s m) ≤ ℓ := by
    rw [r_tabArg]
    exact hrr
  have hzl : z.length = 2 ^ ℓ := by rw [← hf]; simp
  have hz' := (tabZOk_iff I.K _ ℓ z hr hzl).1 hz
  obtain ⟨cert, hcl, hnot⟩ := exists_cert_of_table I.K hz' f hf hc
  refine ⟨cert, ?_, hnot⟩
  rw [hcl, r_tabArg]
  rfl

end Cslib.Complexity.TwoQueries
