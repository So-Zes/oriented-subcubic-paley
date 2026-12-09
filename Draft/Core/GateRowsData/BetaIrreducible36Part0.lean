module

public import Draft.Core.GateRowsData.BetaIrreducible36Rows0
public import Draft.Core.GateRowsData.BetaIrreducible36Rows1
public import Draft.Core.GateRowsData.BetaIrreducible36Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible36Book

theorem complete1544 : BetaIrreducible36Modes.m1544.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible36Rows0.span1544

theorem complete2354 : BetaIrreducible36Modes.m2354.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible36Rows0.span2354.append BetaIrreducible36Rows1.span2354)

theorem complete896 : BetaIrreducible36Modes.m896.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible36Rows1.span896.append BetaIrreducible36Rows2.span896)


end Seven.GateBits.BetaIrreducible36Book
