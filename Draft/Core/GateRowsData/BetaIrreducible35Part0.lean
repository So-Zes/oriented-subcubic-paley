module

public import Draft.Core.GateRowsData.BetaIrreducible35Rows0
public import Draft.Core.GateRowsData.BetaIrreducible35Rows1
public import Draft.Core.GateRowsData.BetaIrreducible35Rows2
public import Draft.Core.GateRowsData.BetaIrreducible35Rows3

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible35Book

theorem complete992 : BetaIrreducible35Modes.m992.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible35Rows0.span992

theorem complete2288 : BetaIrreducible35Modes.m2288.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible35Rows0.span2288.append BetaIrreducible35Rows1.span2288)

theorem complete830 : BetaIrreducible35Modes.m830.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible35Rows1.span830.append BetaIrreducible35Rows2.span830)

theorem complete1220 : BetaIrreducible35Modes.m1220.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible35Rows2.span1220.append BetaIrreducible35Rows3.span1220)


end Seven.GateBits.BetaIrreducible35Book
