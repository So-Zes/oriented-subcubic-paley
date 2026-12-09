module

public import Draft.Core.GateRowsData.BetaIrreducible7Rows21
public import Draft.Core.GateRowsData.BetaIrreducible7Rows22
public import Draft.Core.GateRowsData.BetaIrreducible7Rows23
public import Draft.Core.GateRowsData.BetaIrreducible7Rows24
public import Draft.Core.GateRowsData.BetaIrreducible7Rows25
public import Draft.Core.GateRowsData.BetaIrreducible7Rows26
public import Draft.Core.GateRowsData.BetaIrreducible7Rows27
public import Draft.Core.GateRowsData.BetaIrreducible7Rows28
public import Draft.Core.GateRowsData.BetaIrreducible7Rows29
public import Draft.Core.GateRowsData.BetaIrreducible7Rows30
public import Draft.Core.GateRowsData.BetaIrreducible7Rows31

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible7Book

theorem complete1650 : BetaIrreducible7Modes.m1650.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible7Rows21.span1650

theorem complete2622 : BetaIrreducible7Modes.m2622.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible7Rows22.span2622.append BetaIrreducible7Rows23.span2622).append (BetaIrreducible7Rows24.span2622.append (BetaIrreducible7Rows25.span2622.append BetaIrreducible7Rows26.span2622)))

theorem complete1164 : BetaIrreducible7Modes.m1164.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible7Rows26.span1164.append (BetaIrreducible7Rows27.span1164.append BetaIrreducible7Rows28.span1164)).append (BetaIrreducible7Rows29.span1164.append (BetaIrreducible7Rows30.span1164.append BetaIrreducible7Rows31.span1164)))


end Seven.GateBits.BetaIrreducible7Book
