module

public import Draft.Core.GateRowsData.AlphaIrreducible16Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible16Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible16Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible16Book

theorem complete1585 : AlphaIrreducible16Modes.m1585.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible16Rows0.span1585

theorem complete1587 : AlphaIrreducible16Modes.m1587.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible16Rows0.span1587

theorem complete1597 : AlphaIrreducible16Modes.m1597.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible16Rows0.span1597.append AlphaIrreducible16Rows1.span1597)

theorem complete1603 : AlphaIrreducible16Modes.m1603.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible16Rows1.span1603

theorem complete1605 : AlphaIrreducible16Modes.m1605.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible16Rows1.span1605

theorem complete1624 : AlphaIrreducible16Modes.m1624.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible16Rows2.span1624


end Seven.GateBits.AlphaIrreducible16Book
