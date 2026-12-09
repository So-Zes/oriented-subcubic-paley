module

public import Draft.Core.GateRowsData.BetaIrreducible6Rows0
public import Draft.Core.GateRowsData.BetaIrreducible6Rows1
public import Draft.Core.GateRowsData.BetaIrreducible6Rows2
public import Draft.Core.GateRowsData.BetaIrreducible6Rows3
public import Draft.Core.GateRowsData.BetaIrreducible6Rows4
public import Draft.Core.GateRowsData.BetaIrreducible6Rows5
public import Draft.Core.GateRowsData.BetaIrreducible6Rows6
public import Draft.Core.GateRowsData.BetaIrreducible6Rows7
public import Draft.Core.GateRowsData.BetaIrreducible6Rows8
public import Draft.Core.GateRowsData.BetaIrreducible6Rows9

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible6Book

theorem complete882 : BetaIrreducible6Modes.m882.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible6Rows0.span882

theorem complete3243 : BetaIrreducible6Modes.m3243.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible6Rows0.span3243.append (BetaIrreducible6Rows1.span3243.append BetaIrreducible6Rows2.span3243))

theorem complete3486 : BetaIrreducible6Modes.m3486.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible6Rows2.span3486.append BetaIrreducible6Rows3.span3486).append (BetaIrreducible6Rows4.span3486.append (BetaIrreducible6Rows5.span3486.append BetaIrreducible6Rows6.span3486)))

theorem complete2028 : BetaIrreducible6Modes.m2028.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible6Rows6.span2028.append BetaIrreducible6Rows7.span2028)

theorem complete3810 : BetaIrreducible6Modes.m3810.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible6Rows7.span3810.append BetaIrreducible6Rows8.span3810)

theorem complete4782 : BetaIrreducible6Modes.m4782.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible6Rows8.span4782.append BetaIrreducible6Rows9.span4782)


end Seven.GateBits.BetaIrreducible6Book
