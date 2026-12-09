module

public import Draft.Core.EndRows.G0
public import Draft.Core.EndRows.G1
public import Draft.Core.EndRows.G2
public import Draft.Core.EndRows.G3
public import Draft.Core.EndRows.G4
public import Draft.Core.EndRows.G5
public import Draft.Core.EndRows.G6
public import Draft.Core.EndRows.G7
public import Draft.Core.EndRows.G8
public import Draft.Core.EndRows.G9
public import Draft.Core.EndRows.G10
public import Draft.Core.EndRows.G11
public import Draft.Core.EndRows.G12
public import Draft.Core.EndRows.G13
public import Draft.Core.EndRows.G14
public import Draft.Core.EndRows.G15
public import Draft.Core.EndRows.G16
public import Draft.Core.EndRows.G17
public import Draft.Core.EndRows.G18
public import Draft.Core.EndRows.G19
public import Draft.Core.EndRows.G20
public import Draft.Core.EndRows.G21
public import Draft.Core.EndRows.G22
public import Draft.Core.EndRows.G23
public import Draft.Core.EndRows.G24
public import Draft.Core.EndRows.G25
public import Draft.Core.EndRows.G26
public import Draft.Core.EndRows.G27
public import Draft.Core.EndRows.G28
public import Draft.Core.EndRows.G29
public import Draft.Core.EndRows.G30
public import Draft.Core.EndRows.G31
public import Draft.Core.EndRows.G32
public import Draft.Core.EndRows.G33
public import Draft.Core.EndRows.G34
public import Draft.Core.EndRows.G35
public import Draft.Core.EndRows.G36
public import Draft.Core.EndRows.G37
public import Draft.Core.EndRows.G38
public import Draft.Core.EndRows.G39
public import Draft.Core.EndRows.G40
public import Draft.Core.EndRows.G41
public import Draft.Core.EndRows.G42
public import Draft.Core.EndRows.G43
public import Draft.Core.EndRows.G44
public import Draft.Core.EndRows.G45
public import Draft.Core.EndRows.G46
public import Draft.Core.EndRows.G47
public import Draft.Core.EndRows.G48
public import Draft.Core.EndRows.G49

@[expose] public section

/-! # Complete certificate for every signed tight end -/

namespace Seven.EndGate

open Compute

set_option maxRecDepth 10000

theorem end_rows : Rows := by
  rintro ⟨i, hi⟩ v
  match i, hi with
  | 0, _ => exact case0 v
  | 1, _ => exact case1 v
  | 2, _ => exact case2 v
  | 3, _ => exact case3 v
  | 4, _ => exact case4 v
  | 5, _ => exact case5 v
  | 6, _ => exact case6 v
  | 7, _ => exact case7 v
  | 8, _ => exact case8 v
  | 9, _ => exact case9 v
  | 10, _ => exact case10 v
  | 11, _ => exact case11 v
  | 12, _ => exact case12 v
  | 13, _ => exact case13 v
  | 14, _ => exact case14 v
  | 15, _ => exact case15 v
  | 16, _ => exact case16 v
  | 17, _ => exact case17 v
  | 18, _ => exact case18 v
  | 19, _ => exact case19 v
  | 20, _ => exact case20 v
  | 21, _ => exact case21 v
  | 22, _ => exact case22 v
  | 23, _ => exact case23 v
  | 24, _ => exact case24 v
  | 25, _ => exact case25 v
  | 26, _ => exact case26 v
  | 27, _ => exact case27 v
  | 28, _ => exact case28 v
  | 29, _ => exact case29 v
  | 30, _ => exact case30 v
  | 31, _ => exact case31 v
  | 32, _ => exact case32 v
  | 33, _ => exact case33 v
  | 34, _ => exact case34 v
  | 35, _ => exact case35 v
  | 36, _ => exact case36 v
  | 37, _ => exact case37 v
  | 38, _ => exact case38 v
  | 39, _ => exact case39 v
  | 40, _ => exact case40 v
  | 41, _ => exact case41 v
  | 42, _ => exact case42 v
  | 43, _ => exact case43 v
  | 44, _ => exact case44 v
  | 45, _ => exact case45 v
  | 46, _ => exact case46 v
  | 47, _ => exact case47 v
  | 48, _ => exact case48 v
  | 49, _ => exact case49 v
  | 50, _ => exact case50 v
  | 51, _ => exact case51 v
  | 52, _ => exact case52 v
  | 53, _ => exact case53 v
  | 54, _ => exact case54 v
  | 55, _ => exact case55 v
  | 56, _ => exact case56 v
  | 57, _ => exact case57 v
  | 58, _ => exact case58 v
  | 59, _ => exact case59 v
  | 60, _ => exact case60 v
  | 61, _ => exact case61 v
  | 62, _ => exact case62 v
  | 63, _ => exact case63 v
  | 64, _ => exact case64 v
  | 65, _ => exact case65 v
  | 66, _ => exact case66 v
  | 67, _ => exact case67 v
  | 68, _ => exact case68 v
  | 69, _ => exact case69 v
  | 70, _ => exact case70 v
  | 71, _ => exact case71 v
  | 72, _ => exact case72 v
  | 73, _ => exact case73 v
  | 74, _ => exact case74 v
  | 75, _ => exact case75 v
  | 76, _ => exact case76 v
  | 77, _ => exact case77 v
  | 78, _ => exact case78 v
  | 79, _ => exact case79 v
  | 80, _ => exact case80 v
  | 81, _ => exact case81 v
  | 82, _ => exact case82 v
  | 83, _ => exact case83 v
  | 84, _ => exact case84 v
  | 85, _ => exact case85 v
  | 86, _ => exact case86 v
  | 87, _ => exact case87 v
  | 88, _ => exact case88 v
  | 89, _ => exact case89 v
  | 90, _ => exact case90 v
  | 91, _ => exact case91 v
  | 92, _ => exact case92 v
  | 93, _ => exact case93 v
  | 94, _ => exact case94 v
  | 95, _ => exact case95 v
  | 96, _ => exact case96 v
  | 97, _ => exact case97 v
  | 98, _ => exact case98 v
  | 99, _ => exact case99 v
  | 100, _ => exact case100 v
  | 101, _ => exact case101 v
  | 102, _ => exact case102 v
  | 103, _ => exact case103 v
  | 104, _ => exact case104 v
  | 105, _ => exact case105 v
  | 106, _ => exact case106 v
  | 107, _ => exact case107 v
  | 108, _ => exact case108 v
  | 109, _ => exact case109 v
  | 110, _ => exact case110 v
  | 111, _ => exact case111 v
  | k+112, h => omega

end Seven.EndGate
