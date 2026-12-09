module

public import Draft.Core.GateRowsData.BetaIrreducible5Rows0
public import Draft.Core.GateRowsData.BetaIrreducible5Rows1
public import Draft.Core.GateRowsData.BetaIrreducible5Rows2
public import Draft.Core.GateRowsData.BetaIrreducible5Rows3
public import Draft.Core.GateRowsData.BetaIrreducible5Rows4
public import Draft.Core.GateRowsData.BetaIrreducible5Rows5
public import Draft.Core.GateRowsData.BetaIrreducible5Rows6

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible5Book

theorem complete3096 : BetaIrreducible5Modes.m3096.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible5Rows0.span3096.append BetaIrreducible5Rows1.span3096)

theorem complete2610 : BetaIrreducible5Modes.m2610.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible5Rows1.span2610.append BetaIrreducible5Rows2.span2610)

theorem complete1152 : BetaIrreducible5Modes.m1152.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible5Rows2.span1152.append BetaIrreducible5Rows3.span1152)

theorem complete1260 : BetaIrreducible5Modes.m1260.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible5Rows3.span1260.append BetaIrreducible5Rows4.span1260)

theorem complete1584 : BetaIrreducible5Modes.m1584.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible5Rows4.span1584.append BetaIrreducible5Rows5.span1584)

theorem complete2394 : BetaIrreducible5Modes.m2394.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible5Rows5.span2394.append BetaIrreducible5Rows6.span2394)


end Seven.GateBits.BetaIrreducible5Book
