module

public import Draft.Core.GateRowsData.BetaIrreducible21Rows0
public import Draft.Core.GateRowsData.BetaIrreducible21Rows1
public import Draft.Core.GateRowsData.BetaIrreducible21Rows10
public import Draft.Core.GateRowsData.BetaIrreducible21Rows11
public import Draft.Core.GateRowsData.BetaIrreducible21Rows12
public import Draft.Core.GateRowsData.BetaIrreducible21Rows13
public import Draft.Core.GateRowsData.BetaIrreducible21Rows14
public import Draft.Core.GateRowsData.BetaIrreducible21Rows15
public import Draft.Core.GateRowsData.BetaIrreducible21Rows16
public import Draft.Core.GateRowsData.BetaIrreducible21Rows2
public import Draft.Core.GateRowsData.BetaIrreducible21Rows3
public import Draft.Core.GateRowsData.BetaIrreducible21Rows4
public import Draft.Core.GateRowsData.BetaIrreducible21Rows5
public import Draft.Core.GateRowsData.BetaIrreducible21Rows6
public import Draft.Core.GateRowsData.BetaIrreducible21Rows7
public import Draft.Core.GateRowsData.BetaIrreducible21Rows8
public import Draft.Core.GateRowsData.BetaIrreducible21Rows9

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible21Book

theorem complete1630 : BetaIrreducible21Modes.m1630.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  BetaIrreducible21Rows0.span1630

theorem complete2602 : BetaIrreducible21Modes.m2602.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible21Rows0.span2602.append (BetaIrreducible21Rows1.span2602.append BetaIrreducible21Rows2.span2602)).append (BetaIrreducible21Rows3.span2602.append (BetaIrreducible21Rows4.span2602.append BetaIrreducible21Rows5.span2602)))

theorem complete1144 : BetaIrreducible21Modes.m1144.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible21Rows5.span1144.append BetaIrreducible21Rows6.span1144).append (BetaIrreducible21Rows7.span1144.append (BetaIrreducible21Rows8.span1144.append BetaIrreducible21Rows9.span1144)))

theorem complete1009 : BetaIrreducible21Modes.m1009.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible21Rows9.span1009.append BetaIrreducible21Rows10.span1009)

theorem complete1252 : BetaIrreducible21Modes.m1252.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible21Rows10.span1252.append (BetaIrreducible21Rows11.span1252.append BetaIrreducible21Rows12.span1252)).append (BetaIrreducible21Rows13.span1252.append (BetaIrreducible21Rows14.span1252.append BetaIrreducible21Rows15.span1252)))

theorem complete2305 : BetaIrreducible21Modes.m2305.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible21Rows15.span2305.append BetaIrreducible21Rows16.span2305)


end Seven.GateBits.BetaIrreducible21Book
