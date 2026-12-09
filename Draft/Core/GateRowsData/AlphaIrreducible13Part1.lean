module

public import Draft.Core.GateRowsData.AlphaIrreducible13Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible13Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible13Book

theorem complete1162 : AlphaIrreducible13Modes.m1162.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible13Rows1.span1162

theorem complete1164 : AlphaIrreducible13Modes.m1164.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible13Rows1.span1164.append AlphaIrreducible13Rows2.span1164)

theorem complete1170 : AlphaIrreducible13Modes.m1170.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible13Rows2.span1170

theorem complete1188 : AlphaIrreducible13Modes.m1188.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible13Rows2.span1188


end Seven.GateBits.AlphaIrreducible13Book
