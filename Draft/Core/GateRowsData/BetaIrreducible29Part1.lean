module

public import Draft.Core.GateRowsData.BetaIrreducible29Rows19
public import Draft.Core.GateRowsData.BetaIrreducible29Rows20
public import Draft.Core.GateRowsData.BetaIrreducible29Rows21
public import Draft.Core.GateRowsData.BetaIrreducible29Rows22
public import Draft.Core.GateRowsData.BetaIrreducible29Rows23
public import Draft.Core.GateRowsData.BetaIrreducible29Rows24
public import Draft.Core.GateRowsData.BetaIrreducible29Rows25
public import Draft.Core.GateRowsData.BetaIrreducible29Rows26
public import Draft.Core.GateRowsData.BetaIrreducible29Rows27
public import Draft.Core.GateRowsData.BetaIrreducible29Rows28
public import Draft.Core.GateRowsData.BetaIrreducible29Rows29
public import Draft.Core.GateRowsData.BetaIrreducible29Rows30
public import Draft.Core.GateRowsData.BetaIrreducible29Rows31
public import Draft.Core.GateRowsData.BetaIrreducible29Rows32
public import Draft.Core.GateRowsData.BetaIrreducible29Rows33
public import Draft.Core.GateRowsData.BetaIrreducible29Rows34

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible29Book

theorem complete2356 : BetaIrreducible29Modes.m2356.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible29Rows19.span2356

theorem complete898 : BetaIrreducible29Modes.m898.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible29Rows19.span898.append BetaIrreducible29Rows20.span898)

theorem complete1006 : BetaIrreducible29Modes.m1006.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible29Rows20.span1006.append (BetaIrreducible29Rows21.span1006.append BetaIrreducible29Rows22.span1006)).append (BetaIrreducible29Rows23.span1006.append (BetaIrreducible29Rows24.span1006.append BetaIrreducible29Rows25.span1006)))

theorem complete2302 : BetaIrreducible29Modes.m2302.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible29Rows25.span2302.append BetaIrreducible29Rows26.span2302).append (BetaIrreducible29Rows27.span2302.append (BetaIrreducible29Rows28.span2302.append BetaIrreducible29Rows29.span2302)))

theorem complete844 : BetaIrreducible29Modes.m844.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible29Rows29.span844.append (BetaIrreducible29Rows30.span844.append BetaIrreducible29Rows31.span844)).append (BetaIrreducible29Rows32.span844.append (BetaIrreducible29Rows33.span844.append BetaIrreducible29Rows34.span844)))


end Seven.GateBits.BetaIrreducible29Book
