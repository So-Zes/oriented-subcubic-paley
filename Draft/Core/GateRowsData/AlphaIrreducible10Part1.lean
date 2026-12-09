module

public import Draft.Core.GateRowsData.AlphaIrreducible10Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible10Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible10Book

theorem complete946 : AlphaIrreducible10Modes.m946.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible10Rows1.span946

theorem complete948 : AlphaIrreducible10Modes.m948.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible10Rows1.span948

theorem complete954 : AlphaIrreducible10Modes.m954.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible10Rows1.span954

theorem complete1061 : AlphaIrreducible10Modes.m1061.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible10Rows1.span1061.append AlphaIrreducible10Rows2.span1061)


end Seven.GateBits.AlphaIrreducible10Book
