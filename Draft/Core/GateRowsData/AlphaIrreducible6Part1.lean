module

public import Draft.Core.GateRowsData.AlphaIrreducible6Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible6Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible6Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible6Book

theorem complete764 : AlphaIrreducible6Modes.m764.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible6Rows0.span764

theorem complete770 : AlphaIrreducible6Modes.m770.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible6Rows0.span770.append AlphaIrreducible6Rows1.span770)

theorem complete772 : AlphaIrreducible6Modes.m772.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible6Rows1.span772

theorem complete778 : AlphaIrreducible6Modes.m778.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible6Rows1.span778.append AlphaIrreducible6Rows2.span778)


end Seven.GateBits.AlphaIrreducible6Book
