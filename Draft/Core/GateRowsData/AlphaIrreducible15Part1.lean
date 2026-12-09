module

public import Draft.Core.GateRowsData.AlphaIrreducible15Rows10
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows11
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows3
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows4
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows5
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows6
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows7
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows8
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows9

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible15Book

theorem complete1573 : AlphaIrreducible15Modes.m1573.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible15Rows3.span1573.append AlphaIrreducible15Rows4.span1573)

theorem complete1577 : AlphaIrreducible15Modes.m1577.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible15Rows4.span1577.append AlphaIrreducible15Rows5.span1577)

theorem complete1579 : AlphaIrreducible15Modes.m1579.Ranked models[1]! AlphaPrefixes.p311 0 136 :=
  ((AlphaIrreducible15Rows5.span1579.append AlphaIrreducible15Rows6.span1579).append (AlphaIrreducible15Rows7.span1579.append (AlphaIrreducible15Rows8.span1579.append AlphaIrreducible15Rows9.span1579)))

theorem complete1581 : AlphaIrreducible15Modes.m1581.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible15Rows9.span1581.append (AlphaIrreducible15Rows10.span1581.append AlphaIrreducible15Rows11.span1581))


end Seven.GateBits.AlphaIrreducible15Book
