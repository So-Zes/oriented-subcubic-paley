module

public import Draft.Core.GateRowsData.BetaIrreducible4Rows26
public import Draft.Core.GateRowsData.BetaIrreducible4Rows27
public import Draft.Core.GateRowsData.BetaIrreducible4Rows28
public import Draft.Core.GateRowsData.BetaIrreducible4Rows29

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible4Book

theorem complete1800 : BetaIrreducible4Modes.m1800.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible4Rows26.span1800.append BetaIrreducible4Rows27.span1800)

theorem complete2772 : BetaIrreducible4Modes.m2772.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible4Rows27.span2772.append BetaIrreducible4Rows28.span2772)

theorem complete1314 : BetaIrreducible4Modes.m1314.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible4Rows28.span1314.append BetaIrreducible4Rows29.span1314)


end Seven.GateBits.BetaIrreducible4Book
