module

public import Draft.Core.GateRowsData.AlphaIrreducible9Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible9Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible9Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible9Book

theorem complete879 : AlphaIrreducible9Modes.m879.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible9Rows0.span879.append AlphaIrreducible9Rows1.span879)

theorem complete883 : AlphaIrreducible9Modes.m883.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible9Rows1.span883

theorem complete885 : AlphaIrreducible9Modes.m885.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible9Rows1.span885

theorem complete896 : AlphaIrreducible9Modes.m896.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible9Rows1.span896

theorem complete898 : AlphaIrreducible9Modes.m898.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible9Rows1.span898

theorem complete902 : AlphaIrreducible9Modes.m902.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible9Rows2.span902


end Seven.GateBits.AlphaIrreducible9Book
