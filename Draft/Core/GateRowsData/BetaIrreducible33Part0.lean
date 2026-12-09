module

public import Draft.Core.GateRowsData.BetaIrreducible33Rows0
public import Draft.Core.GateRowsData.BetaIrreducible33Rows1
public import Draft.Core.GateRowsData.BetaIrreducible33Rows2
public import Draft.Core.GateRowsData.BetaIrreducible33Rows3
public import Draft.Core.GateRowsData.BetaIrreducible33Rows4
public import Draft.Core.GateRowsData.BetaIrreducible33Rows5

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible33Book

theorem complete2378 : BetaIrreducible33Modes.m2378.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible33Rows0.span2378

theorem complete920 : BetaIrreducible33Modes.m920.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible33Rows1.span920

theorem complete1028 : BetaIrreducible33Modes.m1028.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible33Rows1.span1028.append BetaIrreducible33Rows2.span1028)

theorem complete2324 : BetaIrreducible33Modes.m2324.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible33Rows2.span2324.append BetaIrreducible33Rows3.span2324)

theorem complete866 : BetaIrreducible33Modes.m866.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible33Rows3.span866.append BetaIrreducible33Rows4.span866)

theorem complete1226 : BetaIrreducible33Modes.m1226.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible33Rows4.span1226.append BetaIrreducible33Rows5.span1226)


end Seven.GateBits.BetaIrreducible33Book
