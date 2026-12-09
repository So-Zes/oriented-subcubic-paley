module

public import Draft.Core.GateRowsData.AlphaIrreducible4Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible4Rows2
public import Draft.Core.GateRowsData.AlphaIrreducible4Rows3

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible4Book

theorem complete583 : AlphaIrreducible4Modes.m583.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible4Rows1.span583.append AlphaIrreducible4Rows2.span583)

theorem complete589 : AlphaIrreducible4Modes.m589.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible4Rows2.span589

theorem complete599 : AlphaIrreducible4Modes.m599.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible4Rows2.span599.append AlphaIrreducible4Rows3.span599)

theorem complete601 : AlphaIrreducible4Modes.m601.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible4Rows3.span601


end Seven.GateBits.AlphaIrreducible4Book
