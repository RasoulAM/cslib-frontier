/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
public import CslibFrontier.Languages.Electrical.NetlistLines
import Std.Data.HashSet.Lemmas
import Std.Data.TreeSet.Lemmas

/-!
# Netlist text for synchronous gate-level circuits

A reader (`Cslib.Digital.Text.parse`) for the netlists of `Cslib.Digital.Netlist`. The text
shares the lines, words, names and framing of the analog netlist text
(`CslibFrontier.Languages.Electrical.NetlistLines`: a title line, comment lines, one card per
line, and `.end`), but not the analog reader or its circuit model. The format itself is this
library's own.

## The grammar

The text is a list of lines, separated by `\n`; a line's words are separated by spaces, tabs or
carriage returns.

* The **first line is the title** and is ignored.
* Blank lines and **comment lines**, whose first word starts with `*`, are ignored.
* The netlist ends with a line `.end` (in either case) alone. A text without one is rejected,
  and so is any nonblank line after it.
* An **input line** `.input net` declares an input; inputs are numbered in the order of their
  lines.
* An **instance line** starts with the instance name, then its type (in either case), then the
  nets of its pins in a fixed order:

  | line | instance | pins |
  |---|---|---|
  | `name dff q d` | D flip-flop on the common clock | `Q`, `D` |
  | `name not y a` | `y = !a` | `Y`, `A` |
  | `name and y a b` | `y = a && b` | `Y`, `A`, `B` |
  | `name or y a b` | `y = a || b` | `Y`, `A`, `B` |
  | `name xor y a b` | `y = a ⊕ b` | `Y`, `A`, `B` |
  | `name xnor y a b` | `y = !(a ⊕ b)` | `Y`, `A`, `B` |
  | `name lut4 y a b c d init` | lookup table | `Y`, `I0`, `I1`, `I2`, `I3` |

  Flip-flops are numbered in the order of their lines.

* A **lookup table** (`Cslib.Digital.Op.lut4`, the `SB_LUT4` cell of the iCE40 FPGAs) ends with
  its truth table `init`: exactly `16` binary digits, the most significant first, as Yosys writes
  the parameter `LUT_INIT` (`Cslib.Digital.Text.initOf`). The output is bit
  `I0 + 2 I1 + 4 I2 + 8 I3` of `init`, so `1111000000000000` is `I2 && I3`. The netlist has no
  constant nets: a pin that the table ignores is still connected to some net.

**Names** of nets and instances are those of the analog text (`Cslib.Electrical.Text.isName`:
letters, digits and `_ - / + . #`, without `//`), compared exactly; an instance name must not
start with `.`, which marks a directive. Instance names are distinct.

**Nets.** Every net has exactly one driver: an input line, the pin `Q` of a flip-flop or the
pin `Y` of a gate. A net with two drivers, a pin connected to a net without a driver and two
instances with one name are rejected, with the name in the message.

**Combinational loops.** The gates may be written in any order: the reader sorts them so that
each gate comes after the gates driving its operands, keeping the written order where it can
(each step takes the first gate whose operands are all available). If no such order exists, the
gates contain a loop that does not pass through a flip-flop, and the text is rejected with the
nets of one such loop, as in `combinational loop: x -> y -> x`.

**Rejected.** Every other line is rejected with a message: other instance types, directives
other than `.input` and `.end`, wrong numbers of pins and malformed names. Syntax errors are
reported in line order. After parsing, resolution checks duplicate instance names, duplicate
drivers, undriven nets and finally combinational loops, in that order. Drivers are grouped as
inputs, flip-flops and gates. Instance names and uses are checked in flip-flop order before
gate order, so the first semantic error need not be on the earliest line.

## Main definitions

* `Cslib.Digital.Text.ParsedNetlist`: a netlist with the names of its nets and instances.
* `Cslib.Digital.Text.parse`: the reader.
* `Cslib.Digital.Text.initOf`: the truth table of a lookup table.
* `Cslib.Digital.Text.loopMessageImpl`, `Cslib.Digital.Text.scheduleImpl`,
  `Cslib.Digital.Text.firstDupImpl`, `Cslib.Digital.Text.toParsedImpl`,
  `Cslib.Digital.Text.resolveImpl`: hash-table and ordered-ready-set compiler implementations.

## Main results

* `Cslib.Digital.Text.loopMessage_eq_loopMessageImpl`,
  `Cslib.Digital.Text.schedule_eq_scheduleImpl`,
  `Cslib.Digital.Text.firstDup_eq_firstDupImpl`,
  `Cslib.Digital.Text.toParsed_eq_toParsedImpl`,
  `Cslib.Digital.Text.resolve_eq_resolveImpl`: unconditional `@[csimp]` equivalences for
  compiled execution.

## Implementation notes

The whole reader is exposed, including its internal steps (`walk`, `loopFrom`, `firstDup`,
...): the round trip `Cslib.Digital.Text.parse_print` unfolds them in another module, and the
tests decide the reader's output on concrete texts with `decide +kernel`.
-/

@[expose] public section

namespace Cslib.Digital.Text

open Cslib.Electrical.Text (lines lower isName readCards)

/-! ### Cards -/

/-- A flip-flop line: the instance name and the nets of the pins `Q` and `D`. -/
structure FlipFlopCard where
  /-- The instance name. -/
  inst : List Char
  /-- The net of the output `Q`. -/
  q : List Char
  /-- The net of the input `D`. -/
  d : List Char
  deriving DecidableEq

/-- A gate line: the instance name, the net of the output `Y`, the gate and the nets of its
operands, in pin order. -/
structure GateCard where
  /-- The instance name. -/
  inst : List Char
  /-- The net of the output `Y`. -/
  out : List Char
  /-- The gate. -/
  op : Op
  /-- The nets of the operands, in pin order. -/
  args : List (List Char)
  deriving DecidableEq

/-- A line of the text that describes part of the circuit, with names not yet resolved. -/
inductive Card where
  /-- `.input net`. -/
  | input (net : List Char)
  /-- A flip-flop line. -/
  | dff (c : FlipFlopCard)
  /-- A gate line. -/
  | gate (c : GateCard)
  deriving DecidableEq

/-- The gate of type `k` (lower case), if there is one, other than a lookup table (whose line
also carries its truth table). -/
def opOf (k : List Char) : Option Op :=
  if k = "not".toList then some .not
  else if k = "and".toList then some .and
  else if k = "or".toList then some .or
  else if k = "xor".toList then some .xor
  else if k = "xnor".toList then some .xnor
  else none

/-- The truth table of a lookup table, written as `16` binary digits, the most significant
(bit `15`) first. -/
def initOf (w : List Char) : Option (BitVec 16) :=
  if h : w.length = 16 ∧ w.all (fun c => c == '0' || c == '1') = true then
    some ((BitVec.ofBoolListBE (w.map (· == '1'))).cast (by simpa using h.1))
  else none

/-- An instance line with instance name `inst` and the words `ws` after it. -/
def instCard (inst : List Char) : List (List Char) → Except String Card
  | [] => .error ("malformed instance: " ++ String.ofList inst)
  | k :: ws =>
    if !isName inst then .error ("malformed name: " ++ String.ofList inst) else
    if !ws.all isName then .error ("malformed net in " ++ String.ofList inst) else
    if lower k = "dff".toList then
      match ws with
      | [q, d] => .ok (.dff ⟨inst, q, d⟩)
      | _ => .error ("malformed dff: " ++ String.ofList inst)
    else
      match ws with
      | y :: as =>
        if lower k = "lut4".toList then
          match as with
          | [a, b, c, d, w] => match initOf w with
            | some v => .ok (.gate ⟨inst, y, .lut4 v, [a, b, c, d]⟩)
            | none => .error ("malformed LUT_INIT: " ++ String.ofList inst)
          | _ => .error ("wrong number of pins: " ++ String.ofList inst)
        else match opOf (lower k) with
        | some op =>
          if as.length = signature.Arity op then .ok (.gate ⟨inst, y, op, as⟩)
          else .error ("wrong number of pins: " ++ String.ofList inst)
        | none => .error ("unsupported instance: " ++ String.ofList inst ++ " " ++ String.ofList k)
      | [] => .error ("malformed instance: " ++ String.ofList inst)

/-- The card of a line other than a blank, comment or `.end` line, with first word `w` and
further words `ws`: an `.input` line or an instance line. -/
def cardOf (w : List Char) (ws : List (List Char)) : Except String Card :=
  if w.head? == some '.' then
    if lower w == ".input".toList then
      match ws with
      | [n] => if isName n then .ok (.input n) else .error "malformed .input"
      | _ => .error "malformed .input"
    else .error ("unsupported directive: " ++ String.ofList w)
  else instCard w ws

/-- The cards of the lines after the title, up to the `.end` line, which must be present, alone
on its line and followed by blank lines only (`Cslib.Electrical.Text.readCards`, the framing of
the analog text). -/
def cards : List (List Char) → Except String (List Card) := readCards cardOf

/-! ### Sorting the gates -/

/-- Whether the operands of a gate are all among the nets `avail`. -/
def ready (avail : List (List Char)) (c : GateCard) : Bool := c.args.all avail.contains

/-- The gate driving the first operand of `c` that is not yet available. -/
def blocker (avail : List (List Char)) (gs : List GateCard) (c : GateCard) : Option GateCard :=
  (c.args.find? (!avail.contains ·)).bind fun w => gs.find? (·.out == w)

/-- `k` steps from `c` along `blocker`. -/
def walk (avail : List (List Char)) (gs : List GateCard) : ℕ → GateCard → GateCard
  | 0, c => c
  | k + 1, c => match blocker avail gs c with
    | some c' => walk avail gs k c'
    | none => c

/-- The output nets of up to `k` gates along `blocker` from `c`, up to the return to `start`. -/
def loopFrom (avail : List (List Char)) (gs : List GateCard) (start : List Char) :
    ℕ → GateCard → List (List Char)
  | 0, _ => []
  | k + 1, c => match blocker avail gs c with
    | some c' => if c'.out = start then [c'.out] else c'.out :: loopFrom avail gs start k c'
    | none => []

/-- The message for gates `gs` none of which is ready: a loop of nets, found by walking along
the missing operands (every net has a driver, so the walk stays among `gs` and enters a loop). -/
def loopMessage (avail : List (List Char)) (gs : List GateCard) : String :=
  match gs with
  | [] => "combinational loop"
  | c :: _ =>
    let c' := walk avail gs gs.length c
    "combinational loop: " ++ String.ofList ([' ', '-', '>', ' '].intercalate
      (c'.out :: loopFrom avail gs c'.out gs.length c'))

/-- **Sorting the gates**: repeatedly take the first gate whose operands are available, from
the nets `avail`; `fuel` is the number of gates. A loop is rejected. -/
def schedule (avail : List (List Char)) : ℕ → List GateCard → Except String (List GateCard)
  | _, [] => .ok []
  | 0, _ :: _ => .error "combinational loop"
  | fuel + 1, gs =>
    match gs.find? (ready avail) with
    | some c => match schedule (avail ++ [c.out]) fuel (gs.erase c) with
      | .ok rest => .ok (c :: rest)
      | .error e => .error e
    | none => .error (loopMessage avail gs)

/-! ### Resolving names -/

/-- A netlist read from text: the circuit, with the names of its nets (inputs, flip-flop
outputs and gate outputs, in the order of their signal numbers) and of its instances. -/
structure ParsedNetlist where
  /-- The circuit. -/
  netlist : Netlist
  /-- The nets of the inputs. -/
  inputNames : List (List Char)
  /-- The instance names of the flip-flops. -/
  regInsts : List (List Char)
  /-- The nets of the flip-flop outputs `Q`. -/
  regNames : List (List Char)
  /-- The instance names of the gates, in sorted order. -/
  gateInsts : List (List Char)
  /-- The nets of the gate outputs `Y`, in sorted order. -/
  gateNames : List (List Char)
  deriving DecidableEq

/-- The names of all nets, in the order of their signal numbers. -/
def ParsedNetlist.netNames (P : ParsedNetlist) : List (List Char) :=
  P.inputNames ++ P.regNames ++ P.gateNames

/-- The first word that occurs twice in a list. -/
def firstDup : List (List Char) → Option (List Char)
  | [] => none
  | w :: ws => if ws.contains w then some w else firstDup ws

/-- The input nets of the cards. -/
def inputsOf (cs : List Card) : List (List Char) :=
  cs.filterMap fun | .input n => some n | _ => none

/-- The flip-flop cards. -/
def flipFlopsOf (cs : List Card) : List FlipFlopCard :=
  cs.filterMap fun | .dff c => some c | _ => none

/-- The gate cards. -/
def gatesOf (cs : List Card) : List GateCard :=
  cs.filterMap fun | .gate c => some c | _ => none

/-- The netlist of sorted gate cards, with nets numbered by `names`. -/
def toParsed (ins : List (List Char)) (ffs : List FlipFlopCard) (sorted : List GateCard) :
    ParsedNetlist :=
  let names := ins ++ ffs.map (·.q) ++ sorted.map (·.out)
  { netlist := { inputs := ins.length, next := ffs.map (names.idxOf ·.d)
                 gates := sorted.map fun c => (c.op, c.args.map names.idxOf) }
    inputNames := ins, regInsts := ffs.map (·.inst), regNames := ffs.map (·.q)
    gateInsts := sorted.map (·.inst), gateNames := sorted.map (·.out) }

/-- **Resolving the names of the cards**: check instance names and drivers, sort the gates and
number the nets. -/
def resolve (cs : List Card) : Except String ParsedNetlist :=
  let ins := inputsOf cs
  let ffs := flipFlopsOf cs
  let gs := gatesOf cs
  let drivers := ins ++ ffs.map (·.q) ++ gs.map (·.out)
  match firstDup (ffs.map (·.inst) ++ gs.map (·.inst)) with
  | some w => .error ("two instances named " ++ String.ofList w)
  | none =>
  match firstDup drivers with
  | some w => .error ("net with two drivers: " ++ String.ofList w)
  | none =>
  match (ffs.map (·.d) ++ gs.flatMap (·.args)).find? (!drivers.contains ·) with
  | some w => .error ("net without a driver: " ++ String.ofList w)
  | none =>
  match schedule (ins ++ ffs.map (·.q)) gs.length gs with
  | .error e => .error e
  | .ok sorted => .ok (toParsed ins ffs sorted)

end Cslib.Digital.Text

end

namespace Cslib.Digital.Text

/-! ### Compiled implementations -/

/-- Map each gate output net to the first gate driving it. -/
private def driverMapLoop (m : Std.HashMap (List Char) GateCard) :
    List GateCard → Std.HashMap (List Char) GateCard
  | [] => m
  | c :: cs => driverMapLoop (m.insertIfNew c.out c) cs

private def blockerFast (availSet : Std.HashSet (List Char))
    (drv : Std.HashMap (List Char) GateCard) (c : GateCard) : Option GateCard :=
  match c.args.find? (!availSet.contains ·) with
  | none => none
  | some w => drv[w]?

private def walkFast (availSet : Std.HashSet (List Char))
    (drv : Std.HashMap (List Char) GateCard) : ℕ → GateCard → GateCard
  | 0, c => c
  | k + 1, c => match blockerFast availSet drv c with
    | some c' => walkFast availSet drv k c'
    | none => c

private def loopFromFast (availSet : Std.HashSet (List Char))
    (drv : Std.HashMap (List Char) GateCard) (start : List Char) :
    ℕ → GateCard → List (List Char) → List (List Char)
  | 0, _, acc => acc.reverse
  | k + 1, c, acc => match blockerFast availSet drv c with
    | some c' =>
      if c'.out == start then (c'.out :: acc).reverse
      else loopFromFast availSet drv start k c' (c'.out :: acc)
    | none => acc.reverse

private theorem driverMapLoop_getElem? (m : Std.HashMap (List Char) GateCard)
    (gs : List GateCard) (w : List Char) :
    (driverMapLoop m gs)[w]? = m[w]?.or (gs.find? (·.out == w)) := by
  induction gs generalizing m with
  | nil => simp [driverMapLoop]
  | cons c cs ih =>
    rw [driverMapLoop, ih, Std.HashMap.getElem?_insertIfNew, List.find?_cons]
    by_cases hwm : w ∈ m
    · have hne : ¬((c.out == w) = true ∧ c.out ∉ m) :=
        fun ⟨h1, h2⟩ => h2 ((beq_iff_eq.1 h1) ▸ hwm)
      rw [ite_eq_right_iff.2 (fun h => absurd h hne), Std.HashMap.getElem?_eq_some_getElem hwm]
      rfl
    · by_cases hcw : c.out = w
      · subst hcw
        simp [hwm]
      · simp [beq_false_of_ne hcw]

private theorem walkFast_eq {avail : List (List Char)} {gs : List GateCard}
    {availSet : Std.HashSet (List Char)} {drv : Std.HashMap (List Char) GateCard}
    (hb : ∀ c, blockerFast availSet drv c = blocker avail gs c) :
    ∀ k c, walkFast availSet drv k c = walk avail gs k c
  | 0, _ => rfl
  | k + 1, c => by
    simp only [walkFast, walk, hb]
    cases blocker avail gs c with
    | none => rfl
    | some c' => exact walkFast_eq hb k c'

private theorem loopFromFast_eq {avail : List (List Char)} {gs : List GateCard}
    {availSet : Std.HashSet (List Char)} {drv : Std.HashMap (List Char) GateCard}
    {start : List Char} (hb : ∀ c, blockerFast availSet drv c = blocker avail gs c) :
    ∀ k c acc, loopFromFast availSet drv start k c acc =
      acc.reverse ++ loopFrom avail gs start k c
  | 0, _, acc => by simp [loopFromFast, loopFrom]
  | k + 1, c, acc => by
    simp only [loopFromFast, loopFrom, hb]
    cases blocker avail gs c with
    | none => simp
    | some c' =>
      by_cases h : c'.out = start <;> simp [h, loopFromFast_eq hb k c' (c'.out :: acc)]

/-- Compiler implementation of `Cslib.Digital.Text.loopMessage` using a `Std.HashSet` for
available nets and a `Std.HashMap` mapping each output net to its first driver gate. -/
public def loopMessageImpl (avail : List (List Char)) (gs : List GateCard) : String :=
  match gs with
  | [] => "combinational loop"
  | c :: _ =>
    let availSet := Std.HashSet.ofList avail
    let drv := driverMapLoop (Std.HashMap.emptyWithCapacity gs.length) gs
    let n := gs.length
    let c' := walkFast availSet drv n c
    "combinational loop: " ++ String.ofList ([' ', '-', '>', ' '].intercalate
      (c'.out :: loopFromFast availSet drv c'.out n c' []))

/-- Proved compiler replacement of `Cslib.Digital.Text.loopMessage` by
`Cslib.Digital.Text.loopMessageImpl`. -/
@[csimp] public theorem loopMessage_eq_loopMessageImpl : @loopMessage = @loopMessageImpl := by
  funext avail gs
  cases gs with
  | nil => rfl
  | cons c cs =>
    have hb : ∀ g, blockerFast (Std.HashSet.ofList avail)
        (driverMapLoop (Std.HashMap.emptyWithCapacity (c :: cs).length) (c :: cs)) g =
        blocker avail (c :: cs) g := fun g => by
      simp only [blockerFast, blocker, Std.HashSet.contains_ofList]
      cases g.args.find? (!avail.contains ·) <;> simp [driverMapLoop_getElem?]
    simp only [loopMessage, loopMessageImpl, walkFast_eq hb, loopFromFast_eq hb,
      List.reverse_nil, List.nil_append]

/-- Mutable remaining-missing-operand vector paired with the ordered set of ready gate indices. -/
private structure RemReady (m : ℕ) where
  rem : Vector ℕ m
  ready : Std.TreeSet ℕ

private def addEdges (adj : Std.HashMap (List Char) (List ℕ)) (i : ℕ) :
    List (List Char) → Std.HashMap (List Char) (List ℕ)
  | [] => adj
  | a :: as => addEdges (adj.insert a (i :: adj.getD a [])) i as

private def buildAdj {m : ℕ} (gs : Vector GateCard m) :
    (k : ℕ) → k ≤ m → Std.HashMap (List Char) (List ℕ) → Std.HashMap (List Char) (List ℕ)
  | 0, _, adj => adj
  | k + 1, hk, adj => buildAdj gs k (Nat.le_of_succ_le hk) (addEdges adj k gs[k].args)

private def initReady {m : ℕ} (rem : Vector ℕ m) :
    (k : ℕ) → k ≤ m → Std.TreeSet ℕ → Std.TreeSet ℕ
  | 0, _, t => t
  | k + 1, hk, t =>
    initReady rem k (Nat.le_of_succ_le hk) (if rem[k] == 0 then t.insert k else t)

private def decrLoop {m : ℕ} (rr : RemReady m) : List ℕ → RemReady m
  | [] => rr
  | j :: js =>
    if h : j < m then
      let v := rr.rem[j] - 1
      decrLoop ⟨rr.rem.set j v, if v == 0 then rr.ready.insert j else rr.ready⟩ js
    else decrLoop rr js

private def activeFrom {m : ℕ} (gs : Vector GateCard m) (done : Vector Bool m)
    (idxs : List (Fin m)) : List GateCard :=
  (idxs.filter (!done[·.val])).map (gs[·.val])

private def schedLoop {m : ℕ} (gs : Vector GateCard m)
    (adj : Std.HashMap (List Char) (List ℕ)) (availInit : List (List Char))
    (left fuel : ℕ) (avail : Std.HashSet (List Char)) (rr : RemReady m)
    (done : Vector Bool m) (acc : List GateCard) : Except String (List GateCard) :=
  match left, fuel with
  | 0, _ => .ok acc.reverse
  | _ + 1, 0 => .error "combinational loop"
  | left' + 1, fuel' + 1 =>
    match rr.ready.min? with
    | none =>
      .error (loopMessageImpl (availInit ++ acc.reverse.map (·.out))
        (activeFrom gs done (List.finRange m)))
    | some idx =>
      if h : idx < m then
        let c := gs[idx]
        let js := if avail.contains c.out then [] else adj.getD c.out []
        let rr' := decrLoop ⟨rr.rem, rr.ready.erase idx⟩ js
        schedLoop gs adj availInit left' fuel' (avail.insert c.out) rr' (done.set idx true)
          (c :: acc)
      else .error "combinational loop"

private theorem countP_insert (avail : Std.HashSet (List Char)) (u : List Char) :
    ∀ xs : List (List Char),
      xs.countP (!avail.contains ·) =
        xs.countP (!(avail.insert u).contains ·) + if avail.contains u then 0 else xs.count u
  | [] => by simp
  | _ :: as => by grind [countP_insert avail u as]

private theorem addEdges_count (i : ℕ) (w : List Char) (j : ℕ) :
    ∀ (m : Std.HashMap (List Char) (List ℕ)) (xs : List (List Char)),
      ((addEdges m i xs).getD w []).count j =
        (m.getD w []).count j + if j = i then xs.count w else 0
  | _, [] => by simp [addEdges]
  | m, a :: as => by grind [addEdges, addEdges_count i w j (m.insert a (i :: m.getD a [])) as]

private theorem buildAdj_count {m : ℕ} (gs : Vector GateCard m) (w : List Char) (j : ℕ) :
    ∀ k (hk : k ≤ m) (adj : Std.HashMap (List Char) (List ℕ)),
      ((buildAdj gs k hk adj).getD w []).count j =
        (adj.getD w []).count j + if h : j < k then gs[j].args.count w else 0
  | 0, _, adj => by simp [buildAdj]
  | k + 1, hk, adj => by
    grind [buildAdj, buildAdj_count gs w j k (Nat.le_of_succ_le hk), addEdges_count]

private theorem mem_initReady {m : ℕ} (rem : Vector ℕ m) (i : ℕ) :
    ∀ k (hk : k ≤ m) (t : Std.TreeSet ℕ),
      i ∈ initReady rem k hk t ↔ i ∈ t ∨ ∃ h : i < k, rem[i] = 0
  | 0, _, t => by simp [initReady]
  | k + 1, hk, t => by grind [initReady, mem_initReady rem i k (Nat.le_of_succ_le hk)]

private theorem decrLoop_spec {m : ℕ} :
    ∀ (js : List ℕ) (rr : RemReady m),
      (∀ j ∈ js, ∃ h : j < m, js.count j ≤ rr.rem[j]) →
      (∀ i (h : i < m), (decrLoop rr js).rem[i] = rr.rem[i] - js.count i) ∧
      (∀ i, i ∈ (decrLoop rr js).ready ↔
        i ∈ rr.ready ∨ ∃ h : i < m, i ∈ js ∧ rr.rem[i] = js.count i)
  | [], _, _ => by simp [decrLoop]
  | j :: js, rr, hjs => by
    obtain ⟨hj, _⟩ := hjs j List.mem_cons_self
    have ⟨h1, h2⟩ := decrLoop_spec js ⟨rr.rem.set j (rr.rem[j] - 1),
      if rr.rem[j] - 1 == 0 then rr.ready.insert j else rr.ready⟩ fun k hk =>
        ⟨(hjs k (List.mem_cons_of_mem _ hk)).fst, by grind [hjs k (List.mem_cons_of_mem _ hk)]⟩
    simp only [decrLoop, dite_eq_left hj]
    exact ⟨fun i hi => (h1 i hi).trans (by grind), fun i => by
      rw [h2 i]
      split_ifs <;> grind [List.count_pos_iff (a := j) (l := js)]⟩

private theorem activeFrom_find?_erase {m : ℕ} {gs : Vector GateCard m} {done : Vector Bool m}
    {avail : List (List Char)} {i : Fin m} :
    ∀ {idxs : List (Fin m)}, idxs.Pairwise (· < ·) → i ∈ idxs → done[i.val] = false →
      ready avail gs[i.val] = true →
      (∀ k ∈ idxs, done[k.val] = false → ready avail gs[k.val] = true → i ≤ k) →
      (activeFrom gs done idxs).find? (ready avail) = some gs[i.val] ∧
        (activeFrom gs done idxs).erase gs[i.val] = activeFrom gs (done.set i.val true) idxs
  | [], _, hi, _, _, _ => absurd hi (by simp)
  | k :: ks, hp, hi, hd, hr, hmin => by
    rcases List.pairwise_cons.mp hp with ⟨hkt, hks⟩
    have hmin' j hj := hmin j (List.mem_cons_of_mem _ hj)
    by_cases hdk : done[k.val] = true
    · simpa [activeFrom, hdk, show (done.set i.val true)[k.val] = true by grind] using
        activeFrom_find?_erase hks (by grind) hd hr hmin'
    · rcases eq_or_ne k i with rfl | hki
      · have hfl := List.filter_congr fun j (hj : j ∈ ks) =>
          show (!(done.set k.val true)[j.val]) = !done[j.val] by grind
        simp [activeFrom, hdk, hr, hfl]
      · have hrf : ready avail gs[k.val] = false := by grind
        have ⟨h1, h2⟩ := activeFrom_find?_erase hks (by grind) hd hr hmin'
        simp only [activeFrom, List.filter_cons, hdk, Bool.not_false, ↓reduceIte, List.map_cons,
          List.find?_cons, hrf, show (done.set i.val true)[k.val] = false by grind,
          List.erase_cons_tail (show ¬(gs[k.val] == gs[i.val]) = true by grind)]
        exact ⟨h1, congrArg (gs[k.val] :: ·) h2⟩

private theorem schedLoop_eq {m : ℕ} {gs : Vector GateCard m}
    {adj : Std.HashMap (List Char) (List ℕ)} {availInit : List (List Char)}
    (hadj : ∀ w j, (adj.getD w []).count j = if h : j < m then gs[j].args.count w else 0) :
    ∀ fuel left avail (rr : RemReady m) done acc,
      left = (activeFrom gs done (List.finRange m)).length →
      (∀ w, avail.contains w = (availInit ++ acc.reverse.map (·.out)).contains w) →
      (∀ i (h : i < m), rr.rem[i] = gs[i].args.countP (!avail.contains ·)) →
      (∀ i (h : i < m), done[i] = true → rr.rem[i] = 0) →
      (∀ i, i ∈ rr.ready ↔ ∃ h : i < m, done[i] = false ∧ rr.rem[i] = 0) →
      schedLoop gs adj availInit left fuel avail rr done acc =
        (schedule (availInit ++ acc.reverse.map (·.out)) fuel
          (activeFrom gs done (List.finRange m))).map (acc.reverse ++ ·)
  | _, 0, _, _, _, _, hleft, _, _, _, _ => by
    simp [schedLoop, List.eq_nil_of_length_eq_zero hleft.symm, schedule, Except.map]
  | 0, _ + 1, _, _, _, _, hleft, _, _, _, _ => by
    cases hact : activeFrom gs _ (List.finRange m) <;> simp_all [schedLoop, schedule, Except.map]
  | fuel' + 1, left' + 1, avail, rr, done, acc, hleft, hav, hrem, hdone, hready => by
    have hrf {i} (hi : i < m) : ready (availInit ++ acc.reverse.map (·.out)) gs[i] = true ↔
        rr.rem[i] = 0 := by
      simp [hrem i hi, ready, hav, or_iff_not_imp_left]
    rw [schedLoop]
    cases hact : activeFrom gs done (List.finRange m) with
    | nil => simp [hact] at hleft
    | cons g0 gs0 =>
      cases hmin : rr.ready.min? with
      | none =>
        have hnone : (g0 :: gs0).find? (ready (availInit ++ acc.reverse.map (·.out))) = none := by
          rw [← hact, List.find?_eq_none]
          grind [activeFrom, Std.TreeSet.min?_eq_none_iff.mp hmin, Std.TreeSet.not_mem_of_isEmpty]
        simp only [schedule, hnone, loopMessage_eq_loopMessageImpl, Except.map]
      | some idx =>
        have ⟨hmem, hle⟩ := Std.TreeSet.min?_eq_some_iff_mem_and_forall.mp hmin
        obtain ⟨hidx, hdi, hri0⟩ := (hready idx).mp hmem
        have ⟨hfind, herase⟩ := activeFrom_find?_erase (i := ⟨idx, hidx⟩)
          (List.pairwise_lt_finRange m) (List.mem_finRange _) hdi ((hrf hidx).mpr hri0)
          fun k _ hdk hrk => Nat.isLE_compare.mp
            (hle k.val ((hready k.val).mpr ⟨k.isLt, hdk, (hrf k.isLt).mp hrk⟩))
        let u := gs[idx].out
        let js := if avail.contains u then [] else adj.getD u []
        have hlen {i} (hi : i < m) :
            gs[i].args.countP (!(avail.insert u).contains ·) + js.count i = rr.rem[i] := by
          by_cases h : avail.contains u <;> simp [js, h, hrem i hi, countP_insert avail u, hadj, hi]
        have ⟨hd1, hd2⟩ := decrLoop_spec js ⟨rr.rem, rr.ready.erase idx⟩ fun j hj =>
          let hjm : j < m := by grind [List.count_pos_iff.mpr hj]
          ⟨hjm, Nat.le_of_add_left_le (hlen hjm).le⟩
        simp only [dite_eq_left hidx]
        rw [schedLoop_eq hadj fuel' left' _ _ _ (gs[idx] :: acc)
          (by grind [List.length_erase_of_mem (List.mem_of_find?_eq_some hfind)])
          (fun w => by grind [List.append_assoc])
          (fun i hi => (hd1 i hi).trans (Nat.eq_sub_of_add_eq (hlen hi)).symm)
          (fun i hi h => by grind [hd1 i hi])
          (fun i => by grind [hd2 i, List.count_pos_iff (a := i) (l := js)])]
        simp only [schedule, hact ▸ hfind, hact ▸ herase, List.reverse_cons, List.map_append,
          List.map_singleton, List.append_assoc]
        cases schedule _ fuel' _ <;> simp [Except.map]

/-- Compiler implementation of `Cslib.Digital.Text.schedule` using Kahn topological sorting with
a static operand-to-gate adjacency map (`Std.HashMap`), a flat remaining-operand `Vector`, and an
ordered `Std.TreeSet ℕ` of ready gate indices to preserve exact earliest-index tie-breaking. -/
public def scheduleImpl (avail : List (List Char)) (fuel : ℕ) (gs : List GateCard) :
    Except String (List GateCard) :=
  match gs, fuel with
  | [], _ => .ok []
  | _ :: _, 0 => .error "combinational loop"
  | gs, fuel =>
    let m := gs.length
    let gsArr : Vector GateCard m := ⟨gs.toArray, List.size_toArray⟩
    let availSet := Std.HashSet.ofList avail
    let rem := gsArr.map fun c => c.args.countP (!availSet.contains ·)
    schedLoop gsArr (buildAdj gsArr m le_rfl (Std.HashMap.emptyWithCapacity m)) avail m fuel
      availSet ⟨rem, initReady rem m le_rfl ∅⟩ (Vector.replicate m false) []

/-- Proved compiler replacement of `Cslib.Digital.Text.schedule` by
`Cslib.Digital.Text.scheduleImpl`. -/
@[csimp] public theorem schedule_eq_scheduleImpl : @schedule = @scheduleImpl := by
  funext avail fuel gs
  match gs, fuel with
  | [], 0 | [], _ + 1 | _ :: _, 0 => rfl
  | g :: rest, fuel' + 1 =>
    simp only [scheduleImpl]
    rw [schedLoop_eq]
    · rw [show activeFrom ⟨(g :: rest).toArray, List.size_toArray⟩ (Vector.replicate _ false)
          (List.finRange _) = g :: rest from
          List.ext_getElem (by simp [activeFrom]) fun _ _ _ => by simp [activeFrom]]
      cases h : schedule avail (fuel' + 1) (g :: rest) <;> simp [Except.map, h]
    all_goals simp [activeFrom, buildAdj_count, mem_initReady, -List.map_cons]

/-- Right-to-left tail-recursive scan tracking seen words and the leftmost duplicate found so
far. -/
private def firstDupLoop (seen : Std.HashSet (List Char)) (best : Option (List Char)) :
    List (List Char) → Option (List Char)
  | [] => best
  | w :: ws =>
    if seen.contains w then firstDupLoop seen (some w) ws
    else firstDupLoop (seen.insert w) best ws

private theorem firstDupLoop_eq (seen : Std.HashSet (List Char)) :
    ∀ (xs ys : List (List Char)), (∀ w, seen.contains w = ys.contains w) →
      firstDupLoop seen (firstDup ys) xs = firstDup (xs.reverse ++ ys)
  | [], _, _ => by simp [firstDupLoop]
  | w :: ws, ys, hseen => by
    rw [firstDupLoop, List.reverse_cons, List.append_assoc, List.singleton_append]
    split_ifs with hw
    · have hfd : firstDup (w :: ys) = some w := by grind [firstDup]
      rw [← hfd]
      exact firstDupLoop_eq seen ws (w :: ys) fun u => by grind
    · have hfd : firstDup (w :: ys) = firstDup ys := by grind [firstDup]
      rw [← hfd]
      exact firstDupLoop_eq (seen.insert w) ws (w :: ys) fun u => by grind

/-- Compiler implementation of `Cslib.Digital.Text.firstDup` using a right-to-left `Std.HashSet`
scan. -/
public def firstDupImpl (l : List (List Char)) : Option (List Char) :=
  firstDupLoop (Std.HashSet.emptyWithCapacity l.length) none l.reverse

/-- Proved compiler replacement of `Cslib.Digital.Text.firstDup` by
`Cslib.Digital.Text.firstDupImpl`. -/
@[csimp] public theorem firstDup_eq_firstDupImpl : @firstDup = @firstDupImpl := by
  funext l
  have h := firstDupLoop_eq (Std.HashSet.emptyWithCapacity l.length) l.reverse [] (by simp)
  simpa [firstDupImpl, firstDup] using h.symm

/-- Record the first occurrence index of each net name in a `Std.HashMap`. -/
private def indexMapLoop (m : Std.HashMap (List Char) ℕ) (i : ℕ) :
    List (List Char) → Std.HashMap (List Char) ℕ
  | [] => m
  | w :: ws => indexMapLoop (m.insertIfNew w i) (i + 1) ws

private theorem indexMapLoop_getElem? (m : Std.HashMap (List Char) ℕ) (i : ℕ)
    (xs : List (List Char)) (w : List Char) :
    (indexMapLoop m i xs)[w]? =
      m[w]?.or (if w ∈ xs then some (i + xs.idxOf w) else none) := by
  induction xs generalizing m i with
  | nil => simp [indexMapLoop]
  | cons a as ih =>
    rw [indexMapLoop, ih, Std.HashMap.getElem?_insertIfNew]
    by_cases hwm : w ∈ m
    · have hne : ¬((a == w) = true ∧ a ∉ m) := fun ⟨h1, h2⟩ => h2 ((beq_iff_eq.1 h1) ▸ hwm)
      rw [ite_eq_right_iff.2 (fun h => absurd h hne), Std.HashMap.getElem?_eq_some_getElem hwm]
      rfl
    · by_cases haw : a = w
      · subst haw
        simp [hwm]
      · simp only [beq_false_of_ne haw, Bool.false_eq_true, false_and, ↓reduceIte,
          Std.HashMap.getElem?_eq_none hwm, Option.none_or, List.mem_cons, Ne.symm haw, false_or,
          List.idxOf_cons_ne _ haw]
        split_ifs
        · congr 1
          omega
        · rfl

/-- Compiler implementation of `Cslib.Digital.Text.toParsed` indexing net names once into a
`Std.HashMap`. -/
public def toParsedImpl (ins : List (List Char)) (ffs : List FlipFlopCard)
    (sorted : List GateCard) : ParsedNetlist :=
  let regNames := ffs.map (·.q)
  let gateNames := sorted.map (·.out)
  let names := ins ++ regNames ++ gateNames
  let n := names.length
  let idx := indexMapLoop (Std.HashMap.emptyWithCapacity n) 0 names
  { netlist := { inputs := ins.length, next := ffs.map (fun ff => idx.getD ff.d n)
                 gates := sorted.map fun c => (c.op, c.args.map fun w => idx.getD w n) }
    inputNames := ins, regInsts := ffs.map (·.inst), regNames := regNames
    gateInsts := sorted.map (·.inst), gateNames := gateNames }

/-- Proved compiler replacement of `Cslib.Digital.Text.toParsed` by
`Cslib.Digital.Text.toParsedImpl`. -/
@[csimp] public theorem toParsed_eq_toParsedImpl : @toParsed = @toParsedImpl := by
  funext ins ffs sorted
  set names := ins ++ ffs.map (·.q) ++ sorted.map (·.out)
  have hidx : ∀ w, (indexMapLoop (Std.HashMap.emptyWithCapacity names.length) 0 names).getD
      w names.length = names.idxOf w := fun w => by
    rw [Std.HashMap.getD_eq_getD_getElem?, indexMapLoop_getElem?]
    simp only [Std.HashMap.getElem?_emptyWithCapacity, Option.none_or, Nat.zero_add]
    split_ifs with hw
    · rfl
    · exact (List.idxOf_eq_length hw).symm
  simp only [toParsed, toParsedImpl, names, hidx]

/-- Compiler implementation of `Cslib.Digital.Text.resolve` checking duplicate names, duplicate
drivers, and undriven nets via `Std.HashSet` before running `Cslib.Digital.Text.scheduleImpl` and
`Cslib.Digital.Text.toParsedImpl`. -/
public def resolveImpl (cs : List Card) : Except String ParsedNetlist :=
  let ins := inputsOf cs
  let ffs := flipFlopsOf cs
  let gs := gatesOf cs
  let regNames := ffs.map (·.q)
  let drivers := ins ++ regNames ++ gs.map (·.out)
  match firstDupImpl (ffs.map (·.inst) ++ gs.map (·.inst)) with
  | some w => .error ("two instances named " ++ String.ofList w)
  | none =>
  match firstDupImpl drivers with
  | some w => .error ("net with two drivers: " ++ String.ofList w)
  | none =>
  let driverSet := Std.HashSet.ofList drivers
  let undriven := match (ffs.find? (!driverSet.contains ·.d)).map (·.d) with
    | some w => some w
    | none => gs.findSome? fun g => g.args.find? (!driverSet.contains ·)
  match undriven with
  | some w => .error ("net without a driver: " ++ String.ofList w)
  | none =>
  match scheduleImpl (ins ++ regNames) gs.length gs with
  | .error e => .error e
  | .ok sorted => .ok (toParsedImpl ins ffs sorted)

/-- Proved compiler replacement of `Cslib.Digital.Text.resolve` by
`Cslib.Digital.Text.resolveImpl`. -/
@[csimp] public theorem resolve_eq_resolveImpl : @resolve = @resolveImpl := by
  funext cs
  simp only [resolve, resolveImpl, firstDup_eq_firstDupImpl, schedule_eq_scheduleImpl,
    toParsed_eq_toParsedImpl, List.find?_append, List.find?_map, List.find?_flatMap,
    Function.comp_def, Std.HashSet.contains_ofList]
  cases ((flipFlopsOf cs).find? (!(inputsOf cs ++ (flipFlopsOf cs).map (·.q) ++
      (gatesOf cs).map (·.out)).contains ·.d)).map (·.d) <;> rfl

end Cslib.Digital.Text

@[expose] public section

namespace Cslib.Digital.Text

open Cslib.Electrical.Text (lines)

/-- **The reader**: the netlist described by a text, or the reason it is rejected. The first line
is the title and is skipped. -/
def parse (s : String) : Except String ParsedNetlist :=
  match cards (lines s.toList).tail with
  | .ok cs => resolve cs
  | .error e => .error e

end Cslib.Digital.Text
