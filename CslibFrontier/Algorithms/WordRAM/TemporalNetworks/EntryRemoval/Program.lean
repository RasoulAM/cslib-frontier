/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Signed.WithTop
public import CslibFrontier.Computability.WordRAM.Realization.ForRange
public import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
public import CslibFrontier.Computability.WordRAM.Realization.Signed
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.Copy
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Tactic.Realize

/-!
# The parts of a program that removes entries from networks with uncertain durations

These are the parts of the program for `ExtendedSTNU.flatten` and `ExtendedSTNU.quickShrink`, with
the certificates that they compile to fixed word-RAM programs. The searches for the distances are
in `EntryRemoval.DistanceMatrix`, and `EntryRemoval.ShrinkProgram` puts the parts together.

Numbers have the codes of `Signed.encode`, and `1` stands for `⊤`.

The program first finds the first time-points of the groups and flattens the network in place. It
fills a matrix with the distances along nonnegative entries. Then each round finishes one
time-point: one from which negative entries lead to finished ones only. After that it tests every
entry once, in place.
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Realization.Signed

/-! ### Operations on codes

The code of `⊤` is `1`, of `z ≥ 0` it is `2 z`, and of `z < 0` it is `2 |z| + 1`. The operations
on finite numbers are those of `Cslib.WordRAM.Realization.Signed`. -/

/-- Whether the first number is at most the second, from their codes: `1` for yes, `0` for no. -/
def cle (a b : ℕ) : ℕ :=
  if b = 1 then 1 else if a = 1 then 0 else if SignedLtWord b a then 0 else 1

/-- The code of the minimum. -/
def cmin (a b : ℕ) : ℕ := if cle a b = 1 then a else b

/-- The code of the maximum. -/
def cmax (a b : ℕ) : ℕ := if cle a b = 1 then b else a

/-- The code of the sum: the result of `signedAddProg`, unless a summand is `⊤`. -/
def cadd (a b : ℕ) : ℕ :=
  if a = 1 then 1 else if b = 1 then 1
  else (Memory.spec 0).clientResult ⟨fun _ => 0, 0⟩ (signedAddProg (a, b))

/-- The code of `-z`, from that of `z`: the result of `signedNegProg`. -/
def cneg (a : ℕ) : ℕ := (Memory.spec 0).clientResult ⟨fun _ => 0, 0⟩ (signedNegProg a)

/-- `cmin` as a call. -/
def minP (a b : ℕ) : Memory.Prog ℕ := pure (cmin a b)

/-- `cmax` as a call. -/
def maxP (a b : ℕ) : Memory.Prog ℕ := pure (cmax a b)

/-- `signedAddProg` with `1` for `⊤`. The write to the scratch cell `c` shows that the sum fits a
word. -/
def addP (c a b : ℕ) : Memory.Prog ℕ := do
  Memory.write c (a + b + 1)
  if a = 1 then pure 1 else if b = 1 then pure 1 else signedAddProg (a, b)

/-- `signedNegProg`. The write to the scratch cell `c` shows that the result fits a word. -/
def negP (c a : ℕ) : Memory.Prog ℕ := do
  Memory.write c (a + 1)
  signedNegProg a

theorem addP_eq (c a b : ℕ) :
    addP c a b = Memory.write c (a + b + 1) >>= fun _ => pure (cadd a b) := by
  unfold addP cadd signedAddProg
  congr 1; funext _
  dsimp only
  split_ifs <;> rfl

theorem negP_eq (c a : ℕ) :
    negP c a = Memory.write c (a + 1) >>= fun _ => pure (cneg a) := by
  unfold negP cneg signedNegProg
  congr 1; funext _
  split_ifs <;> rfl

/-- `cle` as a call. -/
def leP (a b : ℕ) : Memory.Prog ℕ := pure (cle a b)

/-- What determines the addresses of all arrays. -/
structure Lay where
  /-- The number of time-points. -/
  n : ℕ
  /-- The number of links. -/
  m : ℕ
  /-- The first cell of the workspace, after the input. -/
  ws : ℕ

/-- The first cell of the requirements, row by row. -/
@[wram_arith] abbrev Lay.req (_ : Lay) := 3
/-- The first cell of the activations. -/
@[wram_arith] abbrev Lay.act (l : Lay) := 3 + l.n * l.n
/-- The first cell of the ends of the links. -/
@[wram_arith] abbrev Lay.tgt (l : Lay) := l.act + l.m
/-- The first cell of the least durations. -/
@[wram_arith] abbrev Lay.low (l : Lay) := l.tgt + l.m
/-- The first cell of the greatest durations. -/
@[wram_arith] abbrev Lay.upp (l : Lay) := l.low + l.m
/-- The first cell of the waits, row by row. -/
@[wram_arith] abbrev Lay.wait (l : Lay) := l.upp + l.m
/-- The first cell of the distances along nonnegative entries. -/
@[wram_arith] abbrev Lay.P (l : Lay) := l.ws
/-- The first cell of the table for `ExtendedSTNU.worstDist`. The row of an unfinished time-point
has its negative entries. -/
@[wram_arith] abbrev Lay.T (l : Lay) := l.ws + l.n * l.n
/-- The first cell of the table for `ExtendedSTNU.waitDist`. -/
@[wram_arith] abbrev Lay.Q (l : Lay) := l.T + l.n * l.n
/-- The first cell of the counters: `0` for a finished time-point, and otherwise one more than the
number of its negative entries that lead to unfinished ones. -/
@[wram_arith] abbrev Lay.done (l : Lay) := l.Q + l.n * l.m
/-- The first cell of a row of negative entries. -/
@[wram_arith] abbrev Lay.rowN (l : Lay) := l.done + l.n
/-- The first cell of a row of nonnegative entries. -/
@[wram_arith] abbrev Lay.rowP (l : Lay) := l.rowN + l.n
/-- The first cell of the first time-points of the groups. -/
@[wram_arith] abbrev Lay.root (l : Lay) := l.rowP + l.n
/-- The first cell of the times since the first time-points of the groups. -/
@[wram_arith] abbrev Lay.off (l : Lay) := l.root + l.n
/-- The first cell of the output. Before the output is written, it is a scratch cell. -/
@[wram_arith] abbrev Lay.out (l : Lay) := l.off + l.n
/-- A layout as three words, so that it can be an argument of a call. -/
word_enc_structure layWords : Lay where
  n : wordWords, m : wordWords, ws : wordWords

instance : WordEncoding Lay := ⟨3, layWords⟩

/-- memory cell := min of itself and `v` -/
def minAt (a v : ℕ) : Memory.Prog Unit := do
  let c ← Memory.read a
  let r ← minP c v
  Memory.write a r

/-- Starts with every time-point as the first of its group. The times are `0` already. -/
def initRoot (q : Lay × ℕ) : Memory.Prog Unit := Memory.write (q.1.root + q.2) q.2

/-- `STNU.rootStep`: the end of a link with one possible duration gets the values of its start. -/
def rootLink (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, k) := q
  let lo ← Memory.read (l.low + k)
  let up ← Memory.read (l.upp + k)
  let a ← Memory.read (l.act + k)
  let t ← Memory.read (l.tgt + k)
  let r ← Memory.read (l.root + a)
  let o ← Memory.read (l.off + a)
  let o' ← addP l.out lo o
  if lo = up then do
    Memory.write (l.root + t) r
    Memory.write (l.off + t) o'
  else pure ()

/-- One round over the links. -/
def rootRound (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, _) := q
  let _ ← Memory.read 0
  forRangeProg rootLink l l.m

/-- Copies a requirement to `P` if it is negative and leads to another group. -/
def flatNeg (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, i), j) := q
  let ri ← Memory.read (l.root + i)
  let rj ← Memory.read (l.root + j)
  let d ← Memory.read (l.req + i * l.n + j)
  Memory.write (l.P + i * l.n + j) (if ri = rj then 1 else if d % 2 = 1 then d else 1)

/-- Copies the negative requirements of `i` to `P`. -/
def flatNegRow (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, i) := q
  let _ ← Memory.read 0
  forRangeProg flatNeg (l, i) l.n

/-- Lowers the entry of `P` for the first time-point of the group of `y` with the requirement from
`y` to `j`, if that is nonnegative and leads to another group. -/
def flatMove (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, y), j) := q
  let i ← Memory.read (l.root + y)
  let ri ← Memory.read (l.root + i)
  let rj ← Memory.read (l.root + j)
  let o ← Memory.read (l.off + y)
  let d ← Memory.read (l.req + y * l.n + j)
  let u ← addP l.out o d
  minAt (l.P + i * l.n + j) (if ri = rj then 1 else if d % 2 = 0 then u else 1)

/-- Moves the nonnegative requirements of `y`. -/
def flatMoveRow (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, y) := q
  let _ ← Memory.read 0
  forRangeProg flatMove (l, y) l.n

/-- Copies one entry of `P` to the requirements. -/
def copyReq (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, i), j) := q
  let b ← Memory.read (l.P + i * l.n + j)
  Memory.write (l.req + i * l.n + j) b

/-- Copies one row of `P` to the requirements. -/
def copyReqRow (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, i) := q
  let _ ← Memory.read 0
  forRangeProg copyReq (l, i) l.n

/-- Removes a wait inside a group. -/
def flatWait (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), k) := q
  let a ← Memory.read (l.act + k)
  let rx ← Memory.read (l.root + x)
  let ra ← Memory.read (l.root + a)
  if rx = ra then Memory.write (l.wait + x * l.m + k) 1 else pure ()

/-- Removes the waits of `x` inside its group. -/
def flatWaitRow (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, x) := q
  let _ ← Memory.read 0
  forRangeProg flatWait (l, x) l.m

/-- Finds the first time-points of the groups and flattens the network in place. -/
def flattenProg (l : Lay) : Memory.Prog Unit := do
  let _ ← Memory.read 0
  forRangeProg initRoot l l.n
  forRangeProg rootRound l l.n
  forRangeProg flatNegRow l l.n
  forRangeProg flatMoveRow l l.n
  forRangeProg copyReqRow l l.n
  forRangeProg flatWaitRow l l.n

/-- Copies the requirement from `x` to `z` to both rows. -/
def rowReq (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), z) := q
  let r ← Memory.read (l.req + x * l.n + z)
  Memory.write (l.rowN + z) r
  Memory.write (l.rowP + z) r

/-- the wait `wt` for a link that starts at `a` and takes from `lo` to `up` -/
def linkWait (q : Lay × ℕ × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let (l, a, wt, lo, up) := q
  let lo' ← negP l.out lo
  let u ← maxP wt lo'
  minAt (l.rowN + a) u
  let up' ← negP l.out up
  let v ← maxP wt up'
  minAt (l.rowP + a) v

/-- the end of a link -/
def linkEnd (q : Lay × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let (l, a, lo, up) := q
  let lo' ← negP l.out lo
  minAt (l.rowN + a) lo'
  let up' ← negP l.out up
  minAt (l.rowP + a) up'

/-- the start of a link -/
def linkStart (q : Lay × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let (l, t, lo, up) := q
  minAt (l.rowN + t) lo
  minAt (l.rowP + t) up

/-- the links: `x = act k`, `x = tgt k`, and the wait of `x` -/
def rowLink (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), k) := q
  let a ← Memory.read (l.act + k)
  let t ← Memory.read (l.tgt + k)
  let lo ← Memory.read (l.low + k)
  let up ← Memory.read (l.upp + k)
  let wt ← Memory.read (l.wait + x * l.m + k)
  if a = x then linkStart (l, t, lo, up) else pure ()
  if t = x then linkEnd (l, a, lo, up) else pure ()
  linkWait (l, a, wt, lo, up)

/-- Leaves only the negative entries in the one row and the nonnegative ones in the other. -/
def rowSign (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, _), z) := q
  let a ← Memory.read (l.rowN + z)
  Memory.write (l.rowN + z) (if a % 2 = 1 then a else 1)
  let b ← Memory.read (l.rowP + z)
  Memory.write (l.rowP + z) (if b % 2 = 0 then b else 1)

/-- negative and nonnegative entries from `x` -/
def rowProg (l : Lay) (x : ℕ) : Memory.Prog Unit := do
  let _ ← Memory.read 0
  forRangeProg rowReq (l, x) l.n
  forRangeProg rowLink (l, x) l.m
  forRangeProg rowSign (l, x) l.n

/-- Copies one nonnegative entry of the row to `P` and one negative entry to `T`, and counts the
negative entry. -/
def copyP (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), z) := q
  let b ← Memory.read (l.rowP + z)
  Memory.write (l.P + x * l.n + z) b
  let a ← Memory.read (l.rowN + z)
  Memory.write (l.T + x * l.n + z) a
  if a = 1 then pure () else do
    let c ← Memory.read (l.done + x)
    Memory.write (l.done + x) (c + 1)

/-- Fills one row of `P` with the nonnegative entries and one row of `T` with the negative ones. -/
def initP (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, x) := q
  Memory.write (l.done + x) 1
  rowProg l x
  forRangeProg copyP (l, x) l.n

/-- Keeps the candidate, or replaces it by an unfinished time-point whose negative entries lead to
finished ones only. -/
def findStep (q : (Lay × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((l, x), best) := q
  let c ← Memory.read (l.done + x)
  if c = 1 then pure x else pure best

/-- Lowers the entry for `x` and `y` of a table with the negative entry `a` from `x` to `z`. The
table starts at `base` and has rows of `cols` cells. -/
def stepNeg (q : (Lay × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, base, cols, x, z, a), y) := q
  let t ← Memory.read (base + z * cols + y)
  let v ← addP l.out a t
  minAt (base + x * cols + y) v

/-- Lowers the row of `x` in a table with the negative entry from `x` to `z`, if there is one. -/
def stepNegRow (q : (Lay × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, base, cols, x), z) := q
  let a ← Memory.read (l.rowN + z)
  if a = 1 then pure () else forRangeProg stepNeg (l, base, cols, x, z, a) cols

/-- Lowers the entry of `T` for `x` and `y` with the wait `w` of `x` for a link from `a` to `t`. -/
def stepW (q : (Lay × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x, a, t, w), y) := q
  let p ← Memory.read (l.P + t * l.n + y)
  let r ← Memory.read (l.T + a * l.n + y)
  let u ← addP l.out w r
  let v ← maxP p u
  minAt (l.T + x * l.n + y) v

/-- Lowers the row of `x` in `T` with the wait of `x` for the link `k`, if there is one. -/
def stepWRow (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), k) := q
  let w ← Memory.read (l.wait + x * l.m + k)
  if w = 1 then pure () else do
    let a ← Memory.read (l.act + k)
    let t ← Memory.read (l.tgt + k)
    forRangeProg stepW (l, x, a, t, w) l.n

/-- Starts an entry of the row of `x` in `T` with the one of `P`. -/
def startT (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), y) := q
  let p ← Memory.read (l.P + x * l.n + y)
  Memory.write (l.T + x * l.n + y) p

/-- Computes the row of `x` in `T`. The write to the scratch cell shows that the address of the
table fits a word. -/
def fillT (l : Lay) (x : ℕ) : Memory.Prog Unit := do
  Memory.write l.out l.T
  forRangeProg startT (l, x) l.n
  forRangeProg stepNegRow (l, l.T, l.n, x) l.n
  forRangeProg stepWRow (l, x) l.m

/-- Starts an entry of the row of `x` in `Q` with the wait of `x`. -/
def startQ (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), k) := q
  let w ← Memory.read (l.wait + x * l.m + k)
  let t ← Memory.read (l.tgt + k)
  let up ← Memory.read (l.upp + k)
  let u ← negP l.out up
  let v ← minP w u
  Memory.write (l.Q + x * l.m + k) (if t = x then v else w)

/-- Computes the row of `x` in `Q`. The write to the scratch cell is as in `fillT`. -/
def fillQ (l : Lay) (x : ℕ) : Memory.Prog Unit := do
  Memory.write l.out l.Q
  forRangeProg startQ (l, x) l.m
  forRangeProg stepNegRow (l, l.Q, l.m, x) l.n

/-- Marks a time-point as finished. -/
def mark (q : Lay × ℕ) : Memory.Prog Unit := Memory.write (q.1.done + q.2) 0

/-- Counts one entry less for `y` if it is unfinished and has a negative entry that leads to `x`. -/
def uncount (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), y) := q
  let c ← Memory.read (l.done + y)
  let a ← Memory.read (l.T + y * l.n + x)
  if c = 0 then pure () else if a = 1 then pure () else Memory.write (l.done + y) (c - 1)

/-- Finishes one time-point, if one is left. -/
def round (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, _) := q
  let _ ← Memory.read 0
  let x ← forRangeFoldProg findStep l l.n l.n
  if x = l.n then pure () else do
    rowProg l x
    fillT l x
    fillQ l x
    mark (l, x)
    forRangeProg uncount (l, x) l.n

/-- One negative entry to `z` in the test of a negative requirement. -/
def testNegStep (q : ((Lay × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, j), z), best) := q
  let a ← Memory.read (l.rowN + z)
  let t ← Memory.read (l.T + z * l.n + j)
  let u ← addP l.out a t
  minP best u

/-- One entry to `z` in `ExtendedSTNU.groupStep`, for the group of `g`. -/
def testReqStep (q : ((Lay × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, g, j), z), best) := q
  let a ← Memory.read (l.rowN + z)
  let b ← Memory.read (l.rowP + z)
  let t ← Memory.read (l.T + z * l.n + j)
  let r ← Memory.read (l.root + z)
  let u ← addP l.out a t
  let t' ← maxP t 0
  let v ← addP l.out b t'
  let u' ← minP u v
  let w ← minP best u'
  if r = g then pure best else pure w

/-- One wait of `i` and one link in `ExtendedSTNU.groupStep`, for the group of `g`. -/
def testReqLink (q : ((Lay × ℕ × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, i, g, j), k), best) := q
  let a ← Memory.read (l.act + k)
  let t ← Memory.read (l.tgt + k)
  let up ← Memory.read (l.upp + k)
  let w ← Memory.read (l.wait + i * l.m + k)
  let p ← Memory.read (l.T + t * l.n + j)
  let r ← Memory.read (l.T + a * l.n + j)
  let rt ← Memory.read (l.root + t)
  let ra ← Memory.read (l.root + a)
  let o ← Memory.read (l.off + a)
  let p' ← maxP p 0
  let u ← addP l.out w r
  let v ← maxP p' u
  let c ← addP l.out o up
  let c' ← addP l.out c p'
  let v' ← minP v c'
  let b₁ ← minP best v
  let b₂ ← minP best v'
  if rt = g then pure best else if ra = g then pure b₂ else pure b₁

/-- The bound that the test of the requirement `d` from `i` to `j` compares with `d`. -/
def reqBound (q : Lay × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let (l, i, j, d) := q
  let g ← Memory.read (l.root + i)
  if d % 2 = 1 then forRangeFoldProg testNegStep (l, j) l.n 1 else do
    let b ← forRangeFoldProg testReqStep (l, g, j) l.n 1
    forRangeFoldProg testReqLink (l, i, g, j) l.m b

/-- Removes a requirement, tests it, and writes it back if it is needed. Does nothing if there is
none. -/
def testReq (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, i), j) := q
  let d ← Memory.read (l.req + i * l.n + j)
  if d = 1 then pure () else do
    Memory.write (l.req + i * l.n + j) 1
    rowProg l i
    let c ← reqBound (l, i, j, d)
    let e ← leP c d
    if e = 1 then pure () else Memory.write (l.req + i * l.n + j) d

/-- Tests one row of requirements. -/
def testReqRow (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, i) := q
  let _ ← Memory.read 0
  forRangeProg testReq (l, i) l.n

/-- One negative entry from `x` to `z` in the test of a wait. -/
def testWaitStep (q : ((Lay × ℕ × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, k, a, nt), z), best) := q
  let c ← Memory.read (l.rowN + z)
  let t ← Memory.read (l.T + z * l.n + a)
  let r ← Memory.read (l.Q + z * l.m + k)
  let u ← maxP r nt
  let u' ← minP t u
  let v ← addP l.out c u'
  minP best v

/-- Removes a wait, tests it, and writes it back if it is needed. Does nothing if there is none. -/
def testWait (q : (Lay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), k) := q
  let d ← Memory.read (l.wait + x * l.m + k)
  if d = 1 then pure () else do
    Memory.write (l.wait + x * l.m + k) 1
    let a ← Memory.read (l.act + k)
    let t ← Memory.read (l.tgt + k)
    let lo ← Memory.read (l.low + k)
    let up ← Memory.read (l.upp + k)
    -- minus the time: between minus the greatest and minus the least duration
    let lo' ← negP l.out lo
    let up' ← negP l.out up
    let u ← maxP up' d
    let nt ← minP lo' u
    rowProg l x
    let c ← forRangeFoldProg testWaitStep (l, k, a, nt) l.n 1
    let g ← maxP d nt
    let e ← leP c g
    if t = x then pure () else if e = 1 then pure () else Memory.write (l.wait + x * l.m + k) d

/-- Tests one row of waits. -/
def testWaitRow (q : Lay × ℕ) : Memory.Prog Unit := do
  let (l, x) := q
  let _ ← Memory.read 0
  forRangeProg testWait (l, x) l.m

/-- the size of the workspace: three matrices, five rows, the output -/
@[wram_arith] abbrev wsSize (n m : ℕ) : ℕ := 3 * (n * n) + 2 * (n * m) + 5 * n + 1

/-! ### Codes -/

open Cslib.WordRAM.Signed (encode encodeDist encodeDist_coe encode_ne_one)

theorem cle_eq (a b : WithTop ℤ) : cle (encodeDist a) (encodeDist b) = 1 ↔ a ≤ b := by
  cases b with
  | top => simp [cle]
  | coe y => cases a with
    | top => simp [cle, encodeDist_coe, encode_ne_one]
    | coe x =>
      rw [encodeDist_coe, encodeDist_coe, WithTop.coe_le_coe]
      unfold cle
      simp only [encode_ne_one, ite_false, signedLtWord_iff]
      split_ifs with h <;> simp [h, not_lt.mp, not_le.mpr]

theorem cmin_eq (a b : WithTop ℤ) : cmin (encodeDist a) (encodeDist b) = encodeDist (a ⊓ b) := by
  unfold cmin
  by_cases h : a ≤ b
  · rw [ite_eq_left ((cle_eq a b).mpr h), inf_eq_left.mpr h]
  · rw [ite_eq_right (mt (cle_eq a b).mp h), inf_eq_right.mpr (le_of_not_ge h)]

theorem cmax_eq (a b : WithTop ℤ) : cmax (encodeDist a) (encodeDist b) = encodeDist (a ⊔ b) := by
  unfold cmax
  by_cases h : a ≤ b
  · rw [ite_eq_left ((cle_eq a b).mpr h), sup_eq_right.mpr h]
  · rw [ite_eq_right (mt (cle_eq a b).mp h), sup_eq_left.mpr (le_of_not_ge h)]

theorem cadd_eq (a b : WithTop ℤ) : cadd (encodeDist a) (encodeDist b) = encodeDist (a + b) := by
  cases a with
  | top => simp [cadd]
  | coe x => cases b with
    | top => simp [cadd]
    | coe y =>
      rw [← WithTop.coe_add, encodeDist_coe, encodeDist_coe, encodeDist_coe]
      unfold cadd
      simp only [encode_ne_one, ite_false]
      exact clientResult_signedAddProg _ x y

theorem cneg_eq (z : ℤ) : cneg (encodeDist z) = encodeDist ((-z : ℤ) : WithTop ℤ) := by
  rw [encodeDist_coe, encodeDist_coe]; exact clientResult_signedNegProg _ z

/-- The code of a number is odd if the number is negative or infinite. -/
theorem odd_iff (a : WithTop ℤ) : encodeDist a % 2 = 1 ↔ a < 0 ∨ a = ⊤ := by
  cases a with
  | top => simp
  | coe z =>
    rw [encodeDist_coe, Signed.encode_mod_two]
    have h₀ : ((z : WithTop ℤ) < 0) ↔ z < 0 := by exact_mod_cast Iff.rfl
    by_cases h : z < 0 <;> simp [h₀, h]

theorem codd_eq (a : WithTop ℤ) : (if encodeDist a % 2 = 1 then encodeDist a else 1) =
    encodeDist (if a < 0 then a else ⊤) := by
  simp only [odd_iff]
  cases a with
  | top => simp
  | coe z => by_cases h : z < 0 <;> simp [h]

theorem ceven_eq (a : WithTop ℤ) : (if encodeDist a % 2 = 0 then encodeDist a else 1) =
    encodeDist (if 0 ≤ a then a else ⊤) := by
  cases a with
  | top => simp
  | coe z =>
    rw [encodeDist_coe]
    have h₀ : (0 ≤ (z : WithTop ℤ)) ↔ 0 ≤ z := by exact_mod_cast Iff.rfl
    rw [Signed.encode_mod_two]
    by_cases h : z < 0
    · simp [h₀, h, not_le.mpr h]
    · simp [h₀, h, not_lt.mp h, encodeDist_coe]

/-! ### The operations never leave the range of their arguments by much -/

theorem cadd_le (a b : ℕ) : cadd a b ≤ a + b + 1 := by
  unfold cadd signedAddProg
  dsimp only
  split_ifs <;> (try simp only [client_simps]) <;> omega

/-! ### Certificates -/
/-- Reads off what a valid history says about the addresses and the written words. -/
scoped macro (name := unpackHv) "unpack_hv" : tactic => `(tactic|
  simp_all only [ite_true, ite_false, and_self, true_and, and_false, false_and,
    ne_eq, not_false_eq_true, not_true_eq_false, true_implies,
    StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind',
    StateTransitionSpec.runClient_lift, StateTransitionSpec.validHistory_cons,
    StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read,
    Memory.step_write, Memory.valid])

/-- Closes the side goals of the certificates: all words fit. -/
scoped macro (name := certClose) "cert_close" : tactic => `(tactic| (
  try simp only [addP_eq, negP_eq, minAt, minP, maxP, leP, bind_assoc, pure_bind] at *
  try unpack_hv
  try (have := ‹Memory.WellFormed _ _›.frontier_fits; grind [Fits])))

private theorem realizes_minP : Realizes .exact (fun q : ℕ × ℕ => minP q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold minP cmin cle
  realize
  all_goals grind [Fits]

private theorem realizes_maxP : Realizes .exact (fun q : ℕ × ℕ => maxP q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold maxP cmax cle
  realize
  all_goals grind [Fits]

theorem realizesBounded_leP : RealizesBounded .exact (fun q : ℕ × ℕ => leP q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold leP cle
  realize
  all_goals grind [Fits]

private theorem realizes_leP : Realizes .exact (fun q : ℕ × ℕ => leP q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizesBounded_leP.toRealizes

theorem realizesBounded_addP :
    RealizesBounded .exact (fun ((c, a, b) : ℕ × ℕ × ℕ) => addP c a b)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold addP
  realize [signedAddProg_realizesBounded] with hv
  all_goals cert_close

private theorem realizes_addP : Realizes .exact (fun ((c, a, b) : ℕ × ℕ × ℕ) => addP c a b)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizesBounded_addP.toRealizes

private theorem realizes_negP : Realizes .exact (fun q : ℕ × ℕ => negP q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold negP
  realize [signedNegProg_realizes] with hv
  all_goals cert_close

private theorem realizes_minAt : Realizes .exact (fun q : ℕ × ℕ => minAt q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold minAt
  realize [realizes_minP]
  assumption

private theorem realizes_rowReq : Realizes .exact rowReq
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rowReq
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_linkWait : Realizes .exact linkWait
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold linkWait
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_linkEnd : Realizes .exact linkEnd
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold linkEnd
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_linkStart : Realizes .exact linkStart
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold linkStart
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_rowLink : Realizes .exact rowLink
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rowLink
  realize [realizes_linkWait, realizes_linkEnd, realizes_linkStart] with hv
  all_goals cert_close

private theorem realizes_rowSign : Realizes .exact rowSign
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rowSign
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_copyP : Realizes .exact copyP
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold copyP
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_stepNeg : Realizes .exact stepNeg
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold stepNeg
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_stepW : Realizes .exact stepW
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold stepW
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_startT : Realizes .exact startT
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold startT
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_startQ : Realizes .exact startQ
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold startQ
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_uncount : Realizes .exact uncount
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold uncount
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_testNegStep : Realizes .exact testNegStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testNegStep
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_testReqStep : Realizes .exact testReqStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testReqStep
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_testReqLink : Realizes .exact testReqLink
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testReqLink
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem realizes_testWaitStep : Realizes .exact testWaitStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testWaitStep
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

/-! ### Loops -/

private theorem query_rowReq (x) (s : Memory.State) : 1 ≤ memoryCost (rowReq x) s := by
  unfold rowReq
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_rowReq_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg rowReq env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_rowReq (fun x _ => query_rowReq x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_rowLink (x) (s : Memory.State) : 1 ≤ memoryCost (rowLink x) s := by
  unfold rowLink
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_rowLink_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg rowLink env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_rowLink (fun x _ => query_rowLink x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_rowSign (x) (s : Memory.State) : 1 ≤ memoryCost (rowSign x) s := by
  unfold rowSign
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_rowSign_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg rowSign env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_rowSign (fun x _ => query_rowSign x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_copyP (x) (s : Memory.State) : 1 ≤ memoryCost (copyP x) s := by
  unfold copyP
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_copyP_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg copyP env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_copyP (fun x _ => query_copyP x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_stepNeg (x) (s : Memory.State) : 1 ≤ memoryCost (stepNeg x) s := by
  unfold stepNeg
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_stepNeg_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) => forRangeProg stepNeg env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_stepNeg (fun x _ => query_stepNeg x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_stepNegRow : Realizes .exact stepNegRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold stepNegRow
  realize [realizes_stepNeg_loop] with hv
  all_goals cert_close

private theorem query_stepNegRow (x) (s : Memory.State) : 1 ≤ memoryCost (stepNegRow x) s := by
  unfold stepNegRow
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_stepNegRow_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ × ℕ × ℕ) × ℕ) => forRangeProg stepNegRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_stepNegRow (fun x _ => query_stepNegRow x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_stepW (x) (s : Memory.State) : 1 ≤ memoryCost (stepW x) s := by
  unfold stepW
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_stepW_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ × ℕ × ℕ × ℕ) × ℕ) => forRangeProg stepW env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_stepW (fun x _ => query_stepW x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_stepWRow : Realizes .exact stepWRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold stepWRow
  realize [realizes_stepW_loop] with hv
  all_goals cert_close

private theorem query_stepWRow (x) (s : Memory.State) : 1 ≤ memoryCost (stepWRow x) s := by
  unfold stepWRow
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_stepWRow_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg stepWRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_stepWRow (fun x _ => query_stepWRow x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_startT (x) (s : Memory.State) : 1 ≤ memoryCost (startT x) s := by
  unfold startT
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_startT_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg startT env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_startT (fun x _ => query_startT x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_startQ (x) (s : Memory.State) : 1 ≤ memoryCost (startQ x) s := by
  unfold startQ
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_startQ_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg startQ env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_startQ (fun x _ => query_startQ x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_uncount (x) (s : Memory.State) : 1 ≤ memoryCost (uncount x) s := by
  unfold uncount
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_uncount_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg uncount env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_uncount (fun x _ => query_uncount x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_rowProg : Realizes .exact (fun q : Lay × ℕ => rowProg q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rowProg
  realize [realizes_rowReq_loop, realizes_rowLink_loop, realizes_rowSign_loop] with hv
  cert_close

private theorem realizes_initP : Realizes .exact initP
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold initP
  realize [realizes_rowProg, realizes_copyP_loop] with hv
  all_goals cert_close

private theorem query_initP (x) (s : Memory.State) : 1 ≤ memoryCost (initP x) s := by
  unfold initP
  exact one_le_memoryCost_bind_left le_rfl

/-- The loop of `initP` compiles. -/
theorem realizes_initP_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg initP env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_initP (fun x _ => query_initP x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_findStep : Realizes .exact findStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold findStep
  realize with hv
  all_goals cert_close

private theorem query_findStep (x) (s : Memory.State) : 1 ≤ memoryCost (findStep x) s := by
  unfold findStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_findStep_loop :
    Realizes .exact (fun (((env, n), init) : (Lay × ℕ) × ℕ) => forRangeFoldProg findStep env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_findStep fun x _ => query_findStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_fillT : Realizes .exact (fun q : Lay × ℕ => fillT q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold fillT
  realize [realizes_startT_loop, realizes_stepNegRow_loop, realizes_stepWRow_loop] with hv
  all_goals cert_close

private theorem realizes_fillQ : Realizes .exact (fun q : Lay × ℕ => fillQ q.1 q.2)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold fillQ
  realize [realizes_startQ_loop, realizes_stepNegRow_loop] with hv
  all_goals cert_close

private theorem realizes_mark : Realizes .exact mark
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold mark
  realize with hv
  cert_close

private theorem realizes_round : Realizes .exact round
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold round
  realize [realizes_findStep_loop, realizes_rowProg, realizes_fillT, realizes_fillQ,
    realizes_mark, realizes_uncount_loop] with hv
  cert_close

private theorem query_round (x) (s : Memory.State) : 1 ≤ memoryCost (round x) s := by
  unfold round
  exact one_le_memoryCost_bind_left le_rfl

/-- The loop of `round` compiles. -/
theorem realizes_round_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg round env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_round (fun x _ => query_round x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_testNegStep (x) (s : Memory.State) : 1 ≤ memoryCost (testNegStep x) s := by
  unfold testNegStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testNegStep_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg testNegStep env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_testNegStep fun x _ => query_testNegStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem query_testReqStep (x) (s : Memory.State) : 1 ≤ memoryCost (testReqStep x) s := by
  unfold testReqStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testReqStep_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg testReqStep env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_testReqStep fun x _ => query_testReqStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem query_testReqLink (x) (s : Memory.State) : 1 ≤ memoryCost (testReqLink x) s := by
  unfold testReqLink
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testReqLink_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ × ℕ × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg testReqLink env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_testReqLink fun x _ => query_testReqLink x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_reqBound : Realizes .exact reqBound
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold reqBound
  realize [realizes_testNegStep_loop, realizes_testReqStep_loop, realizes_testReqLink_loop] with hv
  all_goals cert_close

private theorem realizes_testReq : Realizes .exact testReq
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testReq
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP,
    realizes_leP, realizes_rowProg, realizes_reqBound] with hv
  all_goals cert_close

private theorem query_testReq (x) (s : Memory.State) : 1 ≤ memoryCost (testReq x) s := by
  unfold testReq
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testReq_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg testReq env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_testReq (fun x _ => query_testReq x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_testReqRow : Realizes .exact testReqRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testReqRow
  realize [realizes_testReq_loop] with hv
  cert_close

private theorem query_testReqRow (x) (s : Memory.State) : 1 ≤ memoryCost (testReqRow x) s := by
  unfold testReqRow
  exact one_le_memoryCost_bind_left le_rfl

/-- The loop of `testReqRow` compiles. -/
theorem realizes_testReqRow_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg testReqRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_testReqRow (fun x _ => query_testReqRow x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem query_testWaitStep (x) (s : Memory.State) : 1 ≤ memoryCost (testWaitStep x) s := by
  unfold testWaitStep
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testWaitStep_loop :
    Realizes .exact (fun (((env, n), init) : ((Lay × ℕ × ℕ × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg testWaitStep env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_testWaitStep fun x _ => query_testWaitStep x _).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_testWait : Realizes .exact testWait
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testWait
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP,
    realizes_leP, realizes_rowProg, realizes_testWaitStep_loop] with hv
  all_goals cert_close

private theorem query_testWait (x) (s : Memory.State) : 1 ≤ memoryCost (testWait x) s := by
  unfold testWait
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_testWait_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg testWait env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_testWait (fun x _ => query_testWait x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_testWaitRow : Realizes .exact testWaitRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold testWaitRow
  realize [realizes_testWait_loop] with hv
  cert_close

private theorem query_testWaitRow (x) (s : Memory.State) : 1 ≤ memoryCost (testWaitRow x) s := by
  unfold testWaitRow
  exact one_le_memoryCost_bind_left le_rfl

/-- The loop of `testWaitRow` compiles. -/
theorem realizes_testWaitRow_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg testWaitRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_testWaitRow (fun x _ => query_testWaitRow x _)
    fun _ _ _ _ _ h _ _ _ => h

/-! ### Flattening -/

private theorem realizes_initRoot : Realizes .exact initRoot
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold initRoot
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  cert_close

private theorem query_initRoot (x) (s : Memory.State) : 1 ≤ memoryCost (initRoot x) s := by
  unfold initRoot
  exact le_rfl

private theorem realizes_initRoot_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg initRoot env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_initRoot (fun x _ => query_initRoot x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_rootLink : Realizes .exact rootLink
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rootLink
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem query_rootLink (x) (s : Memory.State) : 1 ≤ memoryCost (rootLink x) s := by
  unfold rootLink
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_rootLink_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg rootLink env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_rootLink (fun x _ => query_rootLink x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_rootRound : Realizes .exact rootRound
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rootRound
  realize [realizes_rootLink_loop] with hv
  cert_close

private theorem query_rootRound (x) (s : Memory.State) : 1 ≤ memoryCost (rootRound x) s := by
  unfold rootRound
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_rootRound_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg rootRound env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_rootRound (fun x _ => query_rootRound x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_flatNeg : Realizes .exact flatNeg
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold flatNeg
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem query_flatNeg (x) (s : Memory.State) : 1 ≤ memoryCost (flatNeg x) s := by
  unfold flatNeg
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_flatNeg_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg flatNeg env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_flatNeg (fun x _ => query_flatNeg x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_flatNegRow : Realizes .exact flatNegRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold flatNegRow
  realize [realizes_flatNeg_loop] with hv
  cert_close

private theorem query_flatNegRow (x) (s : Memory.State) : 1 ≤ memoryCost (flatNegRow x) s := by
  unfold flatNegRow
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_flatNegRow_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg flatNegRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_flatNegRow (fun x _ => query_flatNegRow x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_flatMove : Realizes .exact flatMove
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold flatMove
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem query_flatMove (x) (s : Memory.State) : 1 ≤ memoryCost (flatMove x) s := by
  unfold flatMove
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_flatMove_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg flatMove env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_flatMove (fun x _ => query_flatMove x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_flatMoveRow : Realizes .exact flatMoveRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold flatMoveRow
  realize [realizes_flatMove_loop] with hv
  cert_close

private theorem query_flatMoveRow (x) (s : Memory.State) : 1 ≤ memoryCost (flatMoveRow x) s := by
  unfold flatMoveRow
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_flatMoveRow_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg flatMoveRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_flatMoveRow (fun x _ => query_flatMoveRow x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_copyReq : Realizes .exact copyReq
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold copyReq
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem query_copyReq (x) (s : Memory.State) : 1 ≤ memoryCost (copyReq x) s := by
  unfold copyReq
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_copyReq_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg copyReq env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_copyReq (fun x _ => query_copyReq x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_copyReqRow : Realizes .exact copyReqRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold copyReqRow
  realize [realizes_copyReq_loop] with hv
  cert_close

private theorem query_copyReqRow (x) (s : Memory.State) : 1 ≤ memoryCost (copyReqRow x) s := by
  unfold copyReqRow
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_copyReqRow_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg copyReqRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_copyReqRow (fun x _ => query_copyReqRow x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_flatWait : Realizes .exact flatWait
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold flatWait
  realize [realizes_minAt, realizes_addP, realizes_maxP, realizes_negP, realizes_minP] with hv
  all_goals cert_close

private theorem query_flatWait (x) (s : Memory.State) : 1 ≤ memoryCost (flatWait x) s := by
  unfold flatWait
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_flatWait_loop : Realizes .exact
    (fun ((env, n) : (Lay × ℕ) × ℕ) => forRangeProg flatWait env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_flatWait (fun x _ => query_flatWait x _)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_flatWaitRow : Realizes .exact flatWaitRow
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold flatWaitRow
  realize [realizes_flatWait_loop] with hv
  cert_close

private theorem query_flatWaitRow (x) (s : Memory.State) : 1 ≤ memoryCost (flatWaitRow x) s := by
  unfold flatWaitRow
  exact one_le_memoryCost_bind_left le_rfl

private theorem realizes_flatWaitRow_loop : Realizes .exact
    (fun ((env, n) : Lay × ℕ) => forRangeProg flatWaitRow env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_flatWaitRow (fun x _ => query_flatWaitRow x _)
    fun _ _ _ _ _ h _ _ _ => h

/-- The first phase compiles. -/
theorem realizes_flattenProg : Realizes .exact flattenProg
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold flattenProg
  realize [realizes_initRoot_loop, realizes_rootRound_loop, realizes_flatNegRow_loop,
    realizes_flatMoveRow_loop, realizes_copyReqRow_loop, realizes_flatWaitRow_loop] with hv
  cert_close

end Cslib.Algorithms.WordRAM.EntryRemoval
