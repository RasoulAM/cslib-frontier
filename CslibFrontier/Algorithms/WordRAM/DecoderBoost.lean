/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Foundations.Data.Code.Basic
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Computability.WordRAM.OutputLowerBound
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Increasing the unique decoding radius

The printed conclusion of [GuruswamiRudraSudan2025, Exercise 2.27] fails
for nontrivial codes. Here the enlarged radius must still allow unique
decoding. For each of the (nq)^c lists of c replacements, prepare a fresh
word, call the supplied decoder and test its output against the original.
A replacement may rewrite a letter with itself.
-/

public section

namespace Cslib.WordRAM.DecoderBoost

open Function
variable {n q w c t T : ℕ}

private def edit (hn : 0 < n) (hq : 0 < q) (d : ℕ) (y : Fin n → Fin q) :=
  update y ⟨d % n, Nat.mod_lt _ hn⟩ ⟨d / n % q, Nat.mod_lt _ hq⟩

private def edits (hn : 0 < n) (hq : 0 < q) :
    ℕ → ℕ → (Fin n → Fin q) → Fin n → Fin q
  | 0, _, y => y
  | k + 1, d, y => edits hn hq k (d / n / q) (edit hn hq d y)

private theorem covers (hn : 0 < n) (hq : 0 < q) (y z : Fin n → Fin q)
    (h : hammingDist y z ≤ c) :
    ∃ d < (n * q) ^ c, edits hn hq c d y = z := by
  induction c generalizing y with
  | zero => exact ⟨0, by simp, by simpa [edits] using h⟩
  | succ k ih =>
    rw [Nat.add_comm] at h
    obtain ⟨u, hu, hz⟩ := exists_hammingDist_le_and_hammingDist_le h
    obtain ⟨i, hi⟩ : ∃ i, update y i (u i) = u := by
      by_cases he : y = u
      · exact ⟨⟨0, hn⟩, by rw [he, update_eq_self]⟩
      obtain ⟨i, hne⟩ := Function.ne_iff.mp he
      exact ⟨i, update_eq_of_hammingDist_le_one hu hne⟩
    obtain ⟨d, hd, he⟩ := ih u hz
    let j := (u i).val + d * q
    let l := i.val + j * n
    have hl : l / n = j := by
      rw [show l = i.val + j * n from rfl, Nat.add_mul_div_right _ _ hn,
        Nat.div_eq_of_lt i.isLt, zero_add]
    have hj : j / q = d := by
      rw [show j = (u i).val + d * q from rfl, Nat.add_mul_div_right _ _ hq,
        Nat.div_eq_of_lt (u i).isLt, zero_add]
    have hr : edit hn hq l y = u := by
      have hp : (⟨l % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
        Fin.ext (by simp [l, Nat.mod_eq_of_lt i.isLt])
      have hv : (⟨l / n % q, Nat.mod_lt _ hq⟩ : Fin q) = u i :=
        Fin.ext (by simp [hl, j, Nat.mod_eq_of_lt (u i).isLt])
      rwa [edit, hp, hv]
    refine ⟨l, ?_, by rw [edits, hl, hj, hr, he]⟩
    rw [pow_succ, Nat.mul_comm n q, ← Nat.mul_assoc, Nat.mul_comm q n]
    apply (Nat.div_lt_iff_lt_mul hn).mp
    rw [hl]
    exact (Nat.div_lt_iff_lt_mul hq).mp (hj ▸ hd)

/-- Register bank shared with the supplied decoder. -/
abbrev registers := 24
/-- Block length. -/
abbrev len : Fin registers := 0
/-- Alphabet size. -/
abbrev radix : Fin registers := 1
/-- Extra replacements. -/
abbrev extra : Fin registers := 2
/-- Enlarged error radius. -/
abbrev radius : Fin registers := 3
/-- Number of replacement lists. -/
abbrev limit : Fin registers := 4
/-- Current replacement list. -/
abbrev cursor : Fin registers := 5
/-- Address of decoder output. -/
abbrev output : Fin registers := 6
private abbrev idx : Fin registers := 7
private abbrev one : Fin registers := 8
private abbrev dgt : Fin registers := 9
private abbrev ptr : Fin registers := 10
private abbrev tmp : Fin registers := 11
private abbrev letter : Fin registers := 12
private abbrev dist : Fin registers := 13

/-- Register convention. Input words occupy cells 0 through n-1, and the
decoder reads the next n cells and writes the following n cells. -/
structure Ready (n q c t d : ℕ) (x : Data registers) : Prop where
  /-- Length. -/
  size : x.regs len = n
  /-- Number of letters. -/
  alphabet : x.regs radix = q
  /-- Number of changes. -/
  changes : x.regs extra = c
  /-- Acceptance threshold. -/
  threshold : x.regs radius = t
  /-- Stop value of the cursor. -/
  stop : x.regs limit = (n * q) ^ c
  /-- Replacement list number. -/
  number : x.regs cursor = d
  /-- Start of returned codeword. -/
  dest : x.regs output = 2 * n

/-- A word encoded by consecutive alphabet indices. -/
@[expose] def Stored (x : Data registers) (b : ℕ) (y : Fin n → Fin q) :=
  ∀ j : Fin n, x.mem (b + j.val) = (y j).val

private def prepare : Code .standard registers := ram[
  one ← #1; idx ← #0;
  while idx < len do [
    tmp ← *idx; ptr ← len + idx; *ptr ← tmp; idx ← idx + one ];
  dgt ← cursor; idx ← #0;
  while idx < extra do [
    ptr ← dgt % len; ptr ← ptr + len; dgt ← dgt / len;
    tmp ← dgt % radix; dgt ← dgt / radix; *ptr ← tmp; idx ← idx + one ] ]

private theorem prepare_exec {d : ℕ} (hn : 0 < n) (hq : 0 < q) (hc : c ≤ n)
    (hw : Fits w (3 * n)) (hf : Fits w ((n * q) ^ c)) (hd : d < (n * q) ^ c)
    (x : Data registers) (hx : Ready n q c t d x) (y : Fin n → Fin q)
    (hy : Stored x 0 y) :
    ∃ z, ExecWithin w prepare x z (6 * n + 9 * c + 8) ∧ Ready n q c t d z ∧
      Stored z 0 y ∧ Stored z n (edits hn hq c d y) := by
  obtain ⟨hl, ha, he, ht, hs, hd', ho⟩ := hx
  have hin (j : Fin n) : x.mem j.val = (y j).val := by simpa using hy j
  let P (k : ℕ) (z : Data registers) :=
    (∀ j : Fin n, z.mem j.val = (y j).val) ∧
    ∀ j : Fin n, j.val < k → z.mem (n + j.val) = (y j).val
  wram_exec [prepare]
  wram_loop_count P limit n cost 4 [hl]
  · intro k hk v m hi ⟨hraw, hprefix⟩
    wram_exec [hi, hl]
    wram_simp
    simp only [Data.write, Data.set, Data.havoc_mem]
    constructor
    · intro j
      exact hraw j
    · intro j hj
      by_cases h : j.val = k
      · rw [← h, update_self, hraw]
      rw [update_of_ne (by omega : n + j.val ≠ n + k), hprefix j (by omega)]
  · rintro v m _ ⟨hraw, hcopy⟩
    let Q (k : ℕ) (z : Data registers) :=
      (∀ j : Fin n, z.mem j.val = (y j).val) ∧ z.regs dgt ≤ d ∧
      ∃ u, (∀ j : Fin n, z.mem (n + j.val) = (u j : Fin q).val) ∧
        edits hn hq (c - k) (z.regs dgt) u = edits hn hq c d y
    wram_exec [hd']
    wram_loop_count Q limit c cost 7 [he]
    · exact ⟨hraw, le_rfl, y, fun j => hcopy j j.isLt, rfl⟩
    · rintro k hk v' m' hi ⟨hkeep, hle, u, hu, hu'⟩
      let a := v' dgt
      have hm := Nat.mod_lt a hn
      have hdv := Nat.div_le_self a n
      have hdq := Nat.div_le_self (a / n) q
      have hmod := Nat.mod_le (a / n) q
      unfold a at *
      wram_exec [hi, hl, ha]
      wram_simp
      simp only [Data.write, Data.set, Data.havoc_mem]
      refine ⟨?_, hdq.trans (hdv.trans hle), edit hn hq (v' dgt) u, ?_, ?_⟩
      · intro j
        exact hkeep j
      · intro j
        by_cases hj : j = (⟨v' dgt % n, hm⟩ : Fin n)
        · subst j
          rw [Nat.add_comm n, update_self, edit, update_self]
        have hne : j.val ≠ v' dgt % n := fun h => hj (Fin.ext h)
        rw [edit, update_of_ne hj, update_of_ne (by omega : n + j.val ≠ v' dgt % n + n), hu]
      · rw [show c - k = c - (k + 1) + 1 by omega, edits] at hu'
        exact hu'
    · rintro v' m' _ ⟨hkeep, _, u, hu, hu'⟩
      simp only [edits] at hu'
      refine ⟨by omega, ?_, ?_, ?_⟩
      · constructor <;> wram_simp [hl, ha, he, ht, hs, hd', ho]
      · intro j; wram_simp [Nat.zero_add, hkeep]
      · rw [← hu']
        intro j; wram_simp [hu]

private def verify : Code .standard registers := ram[
  idx ← #0; dist ← #0; one ← #1;
  while idx < len do [
    tmp ← *idx; ptr ← output + idx; letter ← *ptr;
    if tmp = letter then [ ⟪.skip⟫ ] else [ dist ← dist + one ];
    idx ← idx + one ];
  if radius < dist then [ cursor ← cursor + one ] else [ cursor ← limit ] ]

open Finset

private theorem verify_exec {d : ℕ} (hw : Fits w (3 * n)) (hf : Fits w ((n * q) ^ c))
    (hd : d < (n * q) ^ c) (x : Data registers) (hx : Ready n q c t d x)
    (y z : Fin n → Fin q) (hy : Stored x 0 y) (hz : Stored x (2 * n) z) :
    ∃ u, ExecWithin w verify x u (10 * n + 9) ∧ u.mem = x.mem ∧
      Ready n q c t (if t < hammingDist z y then d + 1 else (n * q) ^ c) u := by
  obtain ⟨hl, ha, he, ht, hs, hd', ho⟩ := hx
  let f (i : ℕ) := if x.mem i = x.mem (2 * n + i) then 0 else 1
  let acc (k : ℕ) := ∑ i ∈ range k, f i
  have heq : acc n = hammingDist z y := by
    unfold acc
    rw [← Fin.sum_univ_eq_sum_range, hammingDist, card_filter]
    apply sum_congr rfl
    intro i _
    have hi : x.mem i.val = (y i).val := by simpa using hy i
    simp [f, hi, hz i, Fin.val_inj, eq_comm]
  have h1 : Fits w 1 := hf.of_le (by omega)
  let P (k : ℕ) (u : Data registers) := u.mem = x.mem ∧ u.regs dist = acc k
  wram_exec [verify]
  wram_loop_count P limit n cost 8 [hl]
  · simp [acc]
  · intro k hk v m hi ⟨hm, hv⟩
    have hle : acc k ≤ k := by
      simpa using sum_le_sum (s := range k) (f := f) (g := fun _ => 1)
        (fun i _ => show f i ≤ 1 by unfold f; split <;> omega)
    have hstep : acc (k + 1) = acc k + f k := sum_range_succ f k
    by_cases h : x.mem k = x.mem (2 * n + k) <;>
      wram_exec [hi, ho, hm, hv, h] <;>
      wram_simp [hi, hm, hv, hstep, f, h, ite_true, ite_false, add_zero]
  · rintro v m _ ⟨hm, hv⟩
    rw [heq] at hv
    by_cases h : t < hammingDist z y <;>
      wram_exec [ht, hv, h, hd', hs] <;>
      wram_simp [hm] <;> constructor <;> wram_simp [hl, ha, he, ht, hs, ho, h, ite_true, ite_false]

variable {C : Set (Fin n → Fin q)}

/-- The supplied decoder is total and returns a codeword even outside its
guaranteed radius. It preserves the original word and the wrapper parameters. -/
@[expose] def Implements (w c t T : ℕ) (D : Code .standard registers)
    (decode : (Fin n → Fin q) → C) : Prop :=
  ∀ (x : Data registers) d u, Ready n q c t d x → Stored x n u →
    ∃ z, ExecWithin w D x z T ∧ Ready n q c t d z ∧
      (∀ i : Fin n, z.mem i.val = x.mem i.val) ∧ Stored z (2 * n) (decode u).val

/-- The register convention is satisfiable at every parameter choice. -/
theorem ready_initial (n q c t d : ℕ) (mem : ℕ → ℕ) :
    Ready n q c t d ⟨![n, q, c, t, (n * q) ^ c, d, 2 * n, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {D : Code .standard registers} {decode : (Fin n → Fin q) → C}

/-- Writing an explicit word into an arbitrary output buffer takes n steps. -/
theorem Implements.length_le (hD : Implements w c t T D decode) (hq : 0 < q) : n ≤ T := by
  let mem (i : ℕ) := if i < 2 * n then 0 else q
  let u : Fin n → Fin q := fun _ => ⟨0, hq⟩
  obtain ⟨z, ⟨s, hs, hr⟩, _, _, hz⟩ := hD _ 0 u (ready_initial n q c t 0 mem) (fun i => by
    change mem (n + i.val) = 0
    exact ite_eq_left (by omega))
  refine (Runs.block_lowerBound (hr.runs_program output) ⟨2 * n, n⟩ ?_).trans hs
  intro i
  change z.mem (2 * n + i.val) ≠ mem (2 * n + i.val)
  rw [hz i, show mem (2 * n + i.val) = q by simp [mem]]
  exact ((decode u).val i).isLt.ne

/-- Enumerate replacement lists until the verified answer meets the target
radius or the list is exhausted. The cursor initially holds zero. -/
def program (D : Code .standard registers) : Code .standard registers :=
  .loop (.lt cursor limit) (.seq prepare (.seq D verify))

/-- Corrected Exercise 2.27. For a positive block length, at most
49 (nq)^c T instructions suffice. One word must hold the enumeration limit,
so fixed c needs O(log(nq)) bits for this counter. -/
theorem decode_exec {e : ℕ} (hn : 0 < n) (hq : 0 < q) (hc : c ≤ n)
    (hw : Fits w (3 * n)) (hf : Fits w ((n * q) ^ c))
    (hD : Implements w c (e + c) T D decode)
    (hdec : ∀ (z : C) u, hammingDist z.val u ≤ e → decode u = z)
    (hsep : 2 * ((e + c : ℕ) : ℕ∞) < Cslib.Code.minDist C)
    (x : Data registers) (hx : Ready n q c (e + c) 0 x)
    (y : Fin n → Fin q) (hy : Stored x 0 y)
    (z : C) (herr : hammingDist z.val y ≤ e + c) :
    ∃ u, ExecWithin w (program D) x u ((n * q) ^ c * (49 * T)) ∧
      Stored u (2 * n) z.val := by
  obtain ⟨v, hv, hv'⟩ := exists_hammingDist_le_and_hammingDist_le herr
  rw [hammingDist_comm] at hv'
  obtain ⟨good, hg, hgood⟩ := covers hn hq y v hv'
  let N := (n * q) ^ c
  let I (s : Data registers) := Ready n q c (e + c) (s.regs cursor) s ∧ Stored s 0 y ∧
    (s.regs cursor ≤ good ∨ s.regs cursor = N ∧ Stored s (2 * n) z.val)
  have hinit : I x := ⟨by rw [hx.number]; exact hx, hy, by left; rw [hx.number]; omega⟩
  have hT := hD.length_le hq
  obtain ⟨u, hu, ⟨hr, _, hout⟩, hend⟩ := ExecWithin.loop_invariant
    (cond := .lt cursor limit) (body := .seq prepare (.seq D verify))
    (T := 45 * T) I (fun s => N - s.regs cursor) (by
      rintro s ⟨hs, hraw, hstate⟩ hlt
      rw [Cond.holds_lt, hs.stop] at hlt
      have hle : s.regs cursor ≤ good := hstate.resolve_right (fun h => hlt.ne h.1)
      obtain ⟨a, ha, hready, hkeep, hword⟩ :=
        prepare_exec hn hq hc hw hf hlt s hs y hraw
      let p := decode (edits hn hq c (s.regs cursor) y)
      obtain ⟨b, hb, hready', hmem, hresult⟩ := hD a _ _ hready hword
      have hraw' : Stored b 0 y := fun j => by
        simpa only [zero_add] using (hmem j).trans (by simpa using hkeep j)
      obtain ⟨u, hu, hsame, hr⟩ := verify_exec hw hf hlt b hready' y p.val hraw' hresult
      have hraw'' : Stored u 0 y := fun j => by rw [hsame]; exact hraw' j
      refine ⟨u, (ha.seq (hb.seq hu)).mono (by omega), ⟨by rw [hr.number]; exact hr,
        hraw'', ?_⟩, ?_⟩
      · rw [hr.number]
        split
        next h =>
          left
          have hne : s.regs cursor ≠ good := by
            intro he
            have he' : p = z := by unfold p; rw [he, hgood, hdec z v hv]
            rw [he'] at h
            exact (not_lt_of_ge herr) h
          omega
        next h =>
          have he : p = z := Subtype.ext (Cslib.Code.eq_of_hammingDist_le_of_two_mul_lt_minDist
            hsep p.property z.property (le_of_not_gt h) herr)
          right
          refine ⟨rfl, fun j => ?_⟩
          rw [hsame, ← he]
          exact hresult j
      · rw [hr.number]
        unfold N
        split <;> omega) hinit
  rw [Cond.holds_lt, hr.stop] at hend
  refine ⟨u, hu.mono ?_, (hout.resolve_left (by omega)).2⟩
  rw [hx.number, Nat.sub_zero]
  have hpos : 0 < N := pow_pos (Nat.mul_pos hn hq) _
  change N * (45 * T + 2) + 2 ≤ N * (49 * T)
  have h := Nat.mul_le_mul_left N (show 45 * T + 2 + 2 ≤ 49 * T by omega)
  rw [Nat.mul_add, Nat.mul_two] at h
  omega

-- A decoder for a singleton code can write its constant output in two steps.
private example : ∃ D, Implements 3 1 1 2 D
    (C := {fun _ : Fin 1 => (0 : Fin 2)}) (fun _ => ⟨fun _ => 0, rfl⟩) := by
  refine ⟨ram[ tmp ← #0; *output ← tmp ], ?_⟩
  intro x d u hx _
  obtain ⟨hl, ha, he, ht, hs, hd, ho⟩ := hx
  wram_exec [ho]
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> wram_simp [hl, ha, he, ht, hs, hd, ho]
  · intro i
    have hi : i.val ≠ 2 := by omega
    wram_simp [hi]
  · intro i
    have hi : i.val = 0 := by omega
    wram_simp [hi]
    rfl

end Cslib.WordRAM.DecoderBoost
