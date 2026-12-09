module

public import Draft.Core.GateRowsData.AlphaIrreducible15Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows2
public import Draft.Core.GateRowsData.AlphaIrreducible15Rows3

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible15Book

theorem complete1351 : AlphaIrreducible15Modes.m1351.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible15Rows0.span1351

theorem complete1359 : AlphaIrreducible15Modes.m1359.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible15Rows0.span1359

theorem complete1553 : AlphaIrreducible15Modes.m1553.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible15Rows0.span1553.append AlphaIrreducible15Rows1.span1553)

theorem complete1555 : AlphaIrreducible15Modes.m1555.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible15Rows1.span1555.append AlphaIrreducible15Rows2.span1555)

theorem complete1561 : AlphaIrreducible15Modes.m1561.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible15Rows2.span1561

theorem complete1571 : AlphaIrreducible15Modes.m1571.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible15Rows2.span1571.append AlphaIrreducible15Rows3.span1571)


end Seven.GateBits.AlphaIrreducible15Book
