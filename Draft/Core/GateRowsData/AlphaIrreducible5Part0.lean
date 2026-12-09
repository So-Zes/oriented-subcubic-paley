module

public import Draft.Core.GateRowsData.AlphaIrreducible5Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible5Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible5Rows2
public import Draft.Core.GateRowsData.AlphaIrreducible5Rows3
public import Draft.Core.GateRowsData.AlphaIrreducible5Rows4
public import Draft.Core.GateRowsData.AlphaIrreducible5Rows5
public import Draft.Core.GateRowsData.AlphaIrreducible5Rows6
public import Draft.Core.GateRowsData.AlphaIrreducible5Rows7

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible5Book

theorem complete605 : AlphaIrreducible5Modes.m605.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible5Rows0.span605.append AlphaIrreducible5Rows1.span605)

theorem complete607 : AlphaIrreducible5Modes.m607.Ranked models[1]! AlphaPrefixes.p311 0 136 :=
  ((AlphaIrreducible5Rows1.span607.append AlphaIrreducible5Rows2.span607).append (AlphaIrreducible5Rows3.span607.append (AlphaIrreducible5Rows4.span607.append AlphaIrreducible5Rows5.span607)))

theorem complete609 : AlphaIrreducible5Modes.m609.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible5Rows5.span609.append AlphaIrreducible5Rows6.span609)

theorem complete613 : AlphaIrreducible5Modes.m613.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible5Rows6.span613.append AlphaIrreducible5Rows7.span613)

theorem complete615 : AlphaIrreducible5Modes.m615.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible5Rows7.span615

theorem complete625 : AlphaIrreducible5Modes.m625.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible5Rows7.span625


end Seven.GateBits.AlphaIrreducible5Book
