/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Languages.Electrical.IbisPrint
import CslibFrontier.Tactic.DecideParse

/-! # Tests for the IBIS reader and printer

The texts below were written for these tests, after the examples of the IBIS 8.0 specification;
they are not vendor files. Every reading is checked by the kernel with `decide_parse`.

* **A small buffer** (`bufText`): a component with a package and three pins (one with its own
  parasitics), and an output model with a voltage range, four current-voltage tables, a ramp and
  a rising and a falling waveform. It is read as `bufFile`, with notes for the ignored keywords
  and subparameters (`[Date]`, `[Manufacturer]`, `Si_location`, `Polarity`,
  `[Temperature Range]`); the file is printable, so it is read back from its printed text.
* **The syntax**: keywords in any case and with `_` for a space, `\r\n` line ends, tabs,
  `[Comment Char]`, and `=` after subparameters are accepted; values with scaling factors and
  units are read exactly.
* **Rejections**: IBIS-AMI (`[Algorithmic Model]`), unsupported keywords, a keyword out of
  place, ambiguous suffixes (`1F`, `1meg`), a missing `[End]`, text after `[End]`, a missing
  `C_comp`, a repeated table, a waveform without `R_fixture`, the `C_comp_*` subparameters and a
  non-ASCII character.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.IbisText

open Cslib.Electrical.Ibis

/-! ### Values -/

example : value? "1.5pF".toList = some (3 / 2000000000000) := by decide +kernel
example : value? "-100.0mA".toList = some (-1 / 10) := by decide +kernel
example : value? "1.2345e-12".toList = some (12345 / 10000000000000000) := by decide +kernel
example : value? "2.2M".toList = some 2200000 := by decide +kernel
example : value? "300ohms".toList = some 300 := by decide +kernel
example : value? "0.0000s".toList = some 0 := by decide +kernel
example : value? "5.0V".toList = some 5 := by decide +kernel
example : value? "1F".toList = none := by decide +kernel
example : value? "1meg".toList = none := by decide +kernel
example : value? "1K".toList = none := by decide +kernel
example : value? ".5".toList = none := by decide +kernel
example : value? "1pF,".toList = none := by decide +kernel

/-! ### A small buffer -/

/-- A small IBIS file, written for this test. -/
def bufText : String := "| A test file
[IBIS Ver]     8.0
[File Name]    buf.ibs
[Date]         December 4, 2026
[Component]    Test Buffer
Si_location    Pin
[Manufacturer] Nobody
[Package]
| variable  typ      min      max
R_pkg       250.0m   225.0m   275.0m
L_pkg       15.0nH   NA       18.0nH
C_pkg       18.0pF   15.0pF   20.0pF
[Pin]  signal_name  model_name  R_pin   L_pin  C_pin
  1    OUT          buf1        200.0m  5.0nH  NA
  2    VCC          POWER
  3    GND          GND
[Model]        buf1
Model_type     Output
Polarity       Non-Inverting
C_comp         2.0pF    1.5pF    NA
[Temperature Range] 27.0 100.0 0.0
[Voltage Range]     3.3V   3.0V   3.6V
[Pulldown]
| Voltage  I(typ)   I(min)   I(max)
  -3.3V    -40.0m   -34.0m   -45.0m
   0.0V      0.0m     0.0m     0.0m
   3.3V     40.0m    34.0m    45.0m
[Pullup]   | Vtable = Vcc - Voutput
  -3.3V     32.0m    NA       NA
   0.0V      0.0m    NA       NA
   3.3V    -32.0m    NA       NA
[GND_Clamp]
  -3.3V    -1.0     NA       NA
   0.0V     0.0     NA       NA
[power clamp]
  -3.3V     1.0     NA       NA
   0.0V     0.0     NA       NA
[Ramp]
dV/dt_r    1.0/0.5n    0.9/0.6n    NA
dV/dt_f    1.0/0.4n    NA          NA
R_load = 50ohms
[Rising Waveform]
R_fixture = 50
V_fixture = 0.0
   0.0ns    0.0V    NA   NA
   1.0ns    1.65V   NA   NA
[Falling Waveform]
R_fixture = 50
V_fixture = 3.3
   0.0ns    3.3V    NA   NA
   1.0ns    1.65V   NA   NA
[End]
"

/-- The table of `[Pullup]` in `bufText`. -/
abbrev pullupTable : List TableRow :=
  [⟨-33/10, some (4/125), none, none⟩, ⟨0, some 0, none, none⟩,
    ⟨33/10, some (-4/125), none, none⟩]

/-- The data of `bufText`. -/
abbrev bufFile : IbisFile where
  version := "8.0".toList
  sections := [
    .component
      { name := "Test Buffer".toList
        package := ⟨⟨1/4, some (9/40), some (11/40)⟩, ⟨3/200000000, none, some (9/500000000)⟩,
          ⟨9/500000000000, some (3/200000000000), some (1/50000000000)⟩⟩
        pins := [⟨"1".toList, "OUT".toList, "buf1".toList,
            some ⟨some (1/5), some (1/200000000), none⟩⟩,
          ⟨"2".toList, "VCC".toList, "POWER".toList, none⟩,
          ⟨"3".toList, "GND".toList, "GND".toList, none⟩] },
    .model
      { name := "buf1".toList
        modelType := .output
        cComp := ⟨1/500000000000, some (3/2000000000000), none⟩
        voltageRange := some ⟨33/10, some 3, some (18/5)⟩
        pulldown := some [⟨-33/10, some (-1/25), some (-17/500), some (-9/200)⟩,
          ⟨0, some 0, some 0, some 0⟩, ⟨33/10, some (1/25), some (17/500), some (9/200)⟩]
        pullup := some pullupTable
        gndClamp := some [⟨-33/10, some (-1), none, none⟩, ⟨0, some 0, none, none⟩]
        powerClamp := some [⟨-33/10, some 1, none, none⟩, ⟨0, some 0, none, none⟩]
        ramp := some ⟨some ⟨⟨1, 1/2000000000⟩, some ⟨9/10, 3/5000000000⟩, none⟩,
          some ⟨⟨1, 1/2500000000⟩, none, none⟩, some 50⟩
        waveforms := [
          ⟨true, [⟨.rFixture, 50⟩, ⟨.vFixture, 0⟩],
            [⟨0, some 0, none, none⟩, ⟨1/1000000000, some (33/20), none, none⟩]⟩,
          ⟨false, [⟨.rFixture, 50⟩, ⟨.vFixture, 33/10⟩],
            [⟨0, some (33/10), none, none⟩, ⟨1/1000000000, some (33/20), none, none⟩]⟩] }]

/-- **The reading of `bufText`**, with its notes. -/
theorem bufText_parse : parse bufText = .ok ⟨bufFile,
    ["ignored: [File Name]", "ignored: [Date]", "ignored: Si_location",
      "ignored: [Manufacturer]", "ignored: Polarity", "ignored: [Temperature Range]"]⟩ := by
  decide_parse

/-- `bufFile` is printable. -/
theorem bufFile_isPrintable : bufFile.isPrintable = true := by decide +kernel

/-- So it is read back from its printed text. -/
example : parse (print bufFile) = .ok ⟨bufFile, []⟩ := parse_print bufFile_isPrintable

/-! ### Syntax -/

/-- A minimal file, with variant spellings: lower-case keywords, `_` for a space, `\r\n` line
ends, tabs, a new comment character and `=` after subparameters. -/
def variantText : String :=
  "[ibis_ver] 7.2\r\n[COMMENT CHAR] #_char\r\n[model]\tm # a comment | not a comment\r\n" ++
  "Model_type = Input\r\nC_comp = 1p NA NA\r\n[end]\r\n# trailing comment\r\n"

example : parse variantText = .ok ⟨⟨"7.2".toList, [.model ⟨"m".toList, .input,
    ⟨1/1000000000000, none, none⟩, none, none, none, none, none, none, []⟩]⟩, []⟩ := by
  decide_parse

/-! ### Rejections -/

/-- The message of a rejected text. -/
def errorOf (s : String) : Option String := (parse s).error?

/-- A minimal model with an extra line `extra` before `[End]`. -/
def withLine (extra : String) : String :=
  "[IBIS Ver] 8.0\n[Model] m\nModel_type Input\nC_comp 1p NA NA\n" ++ extra ++ "[End]\n"

example : errorOf (withLine "[Algorithmic Model]\nExecutable Linux_gcc_64 m.so m.ami\n") =
    some "IBIS-AMI ([Algorithmic Model]) is not supported: its models are executable code" := by
  decide +kernel

example : errorOf (withLine "[Pullup Reference] 3.3\n") =
    some "unsupported keyword: [Pullup Reference]" := by decide +kernel

example : errorOf (withLine "[Pin] signal_name model_name\n 1 A m\n") =
    some "[Pin] is not supported in a [Model]" := by decide +kernel

example : errorOf (withLine "C_comp_pullup 1p NA NA\n") =
    some "unsupported row: C_comp_pullup" := by decide +kernel

example : errorOf (withLine "[Voltage Range] 1F NA NA\n") =
    some "malformed value: 1F" := by decide +kernel

example : errorOf (withLine "[Voltage Range] 1meg NA NA\n") =
    some "malformed value: 1meg" := by decide +kernel

example : errorOf (withLine "[Pullup]\n 0 0 NA NA\n 1 0 NA NA\n[Pullup]\n 0 0 NA NA\n") =
    some "repeated [Pullup]" := by decide +kernel

example : errorOf (withLine "[Rising Waveform]\nV_fixture 0\n 0 0 NA NA\n") =
    some "malformed waveform fixture" := by decide +kernel

example : errorOf "[IBIS Ver] 8.0\n[Model] m\nModel_type Input\n[End]\n" =
    some "missing C_comp" := by decide +kernel

example : errorOf "[IBIS Ver] 8.0\n[Model] m\nModel_type Input\nC_comp 1p NA NA\n" =
    some "missing [End]" := by decide +kernel

example : errorOf (withLine "" ++ "junk\n") = some "text after [End]" := by decide +kernel

example : errorOf "[IBIS Ver] 9.9\n[End]\n" = some "unsupported IBIS version: 9.9" := by
  decide +kernel

example : errorOf "[IBIS Ver] 8.0\n[Model] m\nModel_type Series\nC_comp 1p NA NA\n[End]\n" =
    some "unsupported Model_type: Series" := by decide +kernel

example : errorOf "[IBIS Ver] 8.0\n[Comment Char] µ_char\n[End]\n" =
    some "non-ASCII or control character" := by decide +kernel

/-- A `[Comment Char]` line after `[End]` is text after `[End]`, like any other keyword. -/
example : errorOf "[IBIS Ver] 8.0\n[End]\n[Comment Char] #_char\n# after\n" =
    some "text after [End]" := by decide +kernel

/-- The active comment character starts a comment right after the argument of `[Comment Char]`,
without a blank before it (§3.2 item 5). -/
example : errorOf ("[IBIS Ver] 8.0\n[Comment Char] #_char| inline\n[Model] m\n" ++
    "Model_type Input\nC_comp 1p NA NA # comment\n[End]\n") = none := by decide +kernel

/-- Anything else after the argument is rejected. -/
example : errorOf "[IBIS Ver] 8.0\n[Comment Char] #_charx\n[End]\n" =
    some "malformed [Comment Char]" := by decide +kernel

/-- `R_load = 50`, `R_fixture = 50`, and `V_fixture = 0` are accepted with `=` separated by
spaces, while unspaced `R_fixture=50` is rejected. -/
example :
    errorOf (withLine "[Ramp]\nR_load = 50\n[Rising Waveform]\nR_fixture = 50\nV_fixture = 0\n") =
      none ∧
    errorOf (withLine "[Rising Waveform]\nR_fixture=50\nV_fixture = 0\n 0 0 NA NA\n") =
      some "malformed waveform fixture" := by
  decide +kernel

end CslibFrontierTests.IbisText
