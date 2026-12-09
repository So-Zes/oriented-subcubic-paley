module

public import Draft.Core.GateRowsData.BetaIrreducible37Rows0
public import Draft.Core.GateRowsData.BetaIrreducible37Rows1
public import Draft.Core.GateRowsData.BetaIrreducible37Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible37Book

theorem complete980 : BetaIrreducible37Modes.m980.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible37Rows0.span980

theorem complete2276 : BetaIrreducible37Modes.m2276.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible37Rows0.span2276.append BetaIrreducible37Rows1.span2276)

theorem complete818 : BetaIrreducible37Modes.m818.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible37Rows1.span818.append BetaIrreducible37Rows2.span818)


end Seven.GateBits.BetaIrreducible37Book
