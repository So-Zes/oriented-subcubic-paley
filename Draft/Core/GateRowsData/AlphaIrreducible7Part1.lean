module

public import Draft.Core.GateRowsData.AlphaIrreducible7Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible7Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible7Rows2
public import Draft.Core.GateRowsData.AlphaIrreducible7Rows3
public import Draft.Core.GateRowsData.AlphaIrreducible7Rows4

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible7Book

theorem complete827 : AlphaIrreducible7Modes.m827.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible7Rows0.span827.append AlphaIrreducible7Rows1.span827)

theorem complete833 : AlphaIrreducible7Modes.m833.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible7Rows1.span833.append AlphaIrreducible7Rows2.span833)

theorem complete835 : AlphaIrreducible7Modes.m835.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible7Rows2.span835.append AlphaIrreducible7Rows3.span835)

theorem complete845 : AlphaIrreducible7Modes.m845.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible7Rows3.span845.append AlphaIrreducible7Rows4.span845)


end Seven.GateBits.AlphaIrreducible7Book
