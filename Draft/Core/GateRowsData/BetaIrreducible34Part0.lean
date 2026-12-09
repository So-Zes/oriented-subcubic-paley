module

public import Draft.Core.GateRowsData.BetaIrreducible34Rows0
public import Draft.Core.GateRowsData.BetaIrreducible34Rows1
public import Draft.Core.GateRowsData.BetaIrreducible34Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible34Book

theorem complete1550 : BetaIrreducible34Modes.m1550.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible34Rows0.span1550

theorem complete2360 : BetaIrreducible34Modes.m2360.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible34Rows0.span2360.append BetaIrreducible34Rows1.span2360)

theorem complete902 : BetaIrreducible34Modes.m902.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible34Rows1.span902.append BetaIrreducible34Rows2.span902)


end Seven.GateBits.BetaIrreducible34Book
