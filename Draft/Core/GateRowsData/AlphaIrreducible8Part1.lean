module

public import Draft.Core.GateRowsData.AlphaIrreducible8Rows24
public import Draft.Core.GateRowsData.AlphaIrreducible8Rows25
public import Draft.Core.GateRowsData.AlphaIrreducible8Rows26
public import Draft.Core.GateRowsData.AlphaIrreducible8Rows27
public import Draft.Core.GateRowsData.AlphaIrreducible8Rows28
public import Draft.Core.GateRowsData.AlphaIrreducible8Rows29
public import Draft.Core.GateRowsData.AlphaIrreducible8Rows30
public import Draft.Core.GateRowsData.AlphaIrreducible8Rows31

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible8Book

theorem complete869 : AlphaIrreducible8Modes.m869.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible8Rows24.span869.append AlphaIrreducible8Rows25.span869)

theorem complete871 : AlphaIrreducible8Modes.m871.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible8Rows25.span871

theorem complete875 : AlphaIrreducible8Modes.m875.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible8Rows25.span875.append AlphaIrreducible8Rows26.span875)

theorem complete877 : AlphaIrreducible8Modes.m877.Ranked models[1]! AlphaPrefixes.p311 0 136 :=
  ((AlphaIrreducible8Rows26.span877.append (AlphaIrreducible8Rows27.span877.append AlphaIrreducible8Rows28.span877)).append (AlphaIrreducible8Rows29.span877.append (AlphaIrreducible8Rows30.span877.append AlphaIrreducible8Rows31.span877)))


end Seven.GateBits.AlphaIrreducible8Book
