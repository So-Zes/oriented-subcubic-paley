module

public import Draft.Core.GateRowsData.BetaIrreducible16Rows0
public import Draft.Core.GateRowsData.BetaIrreducible16Rows1
public import Draft.Core.GateRowsData.BetaIrreducible16Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible16Book

theorem complete996 : BetaIrreducible16Modes.m996.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible16Rows0.span996

theorem complete2292 : BetaIrreducible16Modes.m2292.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible16Rows0.span2292.append BetaIrreducible16Rows1.span2292)

theorem complete834 : BetaIrreducible16Modes.m834.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible16Rows1.span834.append BetaIrreducible16Rows2.span834)


end Seven.GateBits.BetaIrreducible16Book
