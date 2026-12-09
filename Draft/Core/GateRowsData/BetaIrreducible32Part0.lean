module

public import Draft.Core.GateRowsData.BetaIrreducible32Rows0
public import Draft.Core.GateRowsData.BetaIrreducible32Rows1
public import Draft.Core.GateRowsData.BetaIrreducible32Rows2
public import Draft.Core.GateRowsData.BetaIrreducible32Rows3
public import Draft.Core.GateRowsData.BetaIrreducible32Rows4

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible32Book

theorem complete2594 : BetaIrreducible32Modes.m2594.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible32Rows0.span2594.append BetaIrreducible32Rows1.span2594)

theorem complete1136 : BetaIrreducible32Modes.m1136.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible32Rows1.span1136.append BetaIrreducible32Rows2.span1136)

theorem complete1244 : BetaIrreducible32Modes.m1244.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible32Rows2.span1244.append BetaIrreducible32Rows3.span1244)

theorem complete1568 : BetaIrreducible32Modes.m1568.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible32Rows3.span1568.append BetaIrreducible32Rows4.span1568)


end Seven.GateBits.BetaIrreducible32Book
