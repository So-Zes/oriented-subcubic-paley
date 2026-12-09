module

public import Draft.Core.GateRowsData.AlphaIrreducible14Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible14Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible14Rows2
public import Draft.Core.GateRowsData.AlphaIrreducible14Rows3
public import Draft.Core.GateRowsData.AlphaIrreducible14Rows4
public import Draft.Core.GateRowsData.AlphaIrreducible14Rows5
public import Draft.Core.GateRowsData.AlphaIrreducible14Rows6
public import Draft.Core.GateRowsData.AlphaIrreducible14Rows7
public import Draft.Core.GateRowsData.AlphaIrreducible14Rows8

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible14Book

theorem complete1301 : AlphaIrreducible14Modes.m1301.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible14Rows0.span1301.append AlphaIrreducible14Rows1.span1301)

theorem complete1303 : AlphaIrreducible14Modes.m1303.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible14Rows1.span1303

theorem complete1309 : AlphaIrreducible14Modes.m1309.Ranked models[1]! AlphaPrefixes.p311 0 136 :=
  ((AlphaIrreducible14Rows1.span1309.append (AlphaIrreducible14Rows2.span1309.append AlphaIrreducible14Rows3.span1309)).append (AlphaIrreducible14Rows4.span1309.append (AlphaIrreducible14Rows5.span1309.append AlphaIrreducible14Rows6.span1309)))

theorem complete1311 : AlphaIrreducible14Modes.m1311.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible14Rows6.span1311.append AlphaIrreducible14Rows7.span1311)

theorem complete1317 : AlphaIrreducible14Modes.m1317.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible14Rows7.span1317

theorem complete1325 : AlphaIrreducible14Modes.m1325.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible14Rows7.span1325.append AlphaIrreducible14Rows8.span1325)


end Seven.GateBits.AlphaIrreducible14Book
