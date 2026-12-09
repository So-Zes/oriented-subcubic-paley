module

public import Draft.Core.GateRowsData.BetaIrreducible14Rows0
public import Draft.Core.GateRowsData.BetaIrreducible14Rows1
public import Draft.Core.GateRowsData.BetaIrreducible14Rows2
public import Draft.Core.GateRowsData.BetaIrreducible14Rows3
public import Draft.Core.GateRowsData.BetaIrreducible14Rows4

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible14Book

theorem complete1248 : BetaIrreducible14Modes.m1248.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible14Rows0.span1248

theorem complete1572 : BetaIrreducible14Modes.m1572.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible14Rows1.span1572

theorem complete2382 : BetaIrreducible14Modes.m2382.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible14Rows1.span2382.append BetaIrreducible14Rows2.span2382)

theorem complete924 : BetaIrreducible14Modes.m924.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible14Rows2.span924.append BetaIrreducible14Rows3.span924)

theorem complete870 : BetaIrreducible14Modes.m870.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible14Rows3.span870.append BetaIrreducible14Rows4.span870)


end Seven.GateBits.BetaIrreducible14Book
