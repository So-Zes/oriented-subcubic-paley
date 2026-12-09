module

public import Draft.Core.GateRowsData.AlphaIrreducible2Rows12
public import Draft.Core.GateRowsData.AlphaIrreducible2Rows13
public import Draft.Core.GateRowsData.AlphaIrreducible2Rows14

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible2Book

theorem complete393 : AlphaIrreducible2Modes.m393.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible2Rows12.span393.append AlphaIrreducible2Rows13.span393)

theorem complete397 : AlphaIrreducible2Modes.m397.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible2Rows14.span397

theorem complete399 : AlphaIrreducible2Modes.m399.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible2Rows14.span399

theorem complete410 : AlphaIrreducible2Modes.m410.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible2Rows14.span410


end Seven.GateBits.AlphaIrreducible2Book
