import Draft.Core.GateRowsData.BetaIrreducible17Rows0
import Draft.Core.GateRowsData.BetaIrreducible17Rows1
import Draft.Core.GateRowsData.BetaIrreducible17Rows10
import Draft.Core.GateRowsData.BetaIrreducible17Rows11
import Draft.Core.GateRowsData.BetaIrreducible17Rows12
import Draft.Core.GateRowsData.BetaIrreducible17Rows13
import Draft.Core.GateRowsData.BetaIrreducible17Rows2
import Draft.Core.GateRowsData.BetaIrreducible17Rows3
import Draft.Core.GateRowsData.BetaIrreducible17Rows4
import Draft.Core.GateRowsData.BetaIrreducible17Rows5
import Draft.Core.GateRowsData.BetaIrreducible17Rows6
import Draft.Core.GateRowsData.BetaIrreducible17Rows7
import Draft.Core.GateRowsData.BetaIrreducible17Rows8
import Draft.Core.GateRowsData.BetaIrreducible17Rows9

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.BetaIrreducible17Book

theorem complete3241 : BetaIrreducible17Modes.m3241.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible17Rows0.span3241.append BetaIrreducible17Rows1.span3241)

theorem complete3484 : BetaIrreducible17Modes.m3484.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible17Rows1.span3484.append BetaIrreducible17Rows2.span3484).append (BetaIrreducible17Rows3.span3484.append (BetaIrreducible17Rows4.span3484.append BetaIrreducible17Rows5.span3484)))

theorem complete2026 : BetaIrreducible17Modes.m2026.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible17Rows5.span2026.append BetaIrreducible17Rows6.span2026)

theorem complete3808 : BetaIrreducible17Modes.m3808.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible17Rows6.span3808.append (BetaIrreducible17Rows7.span3808.append BetaIrreducible17Rows8.span3808))

theorem complete4780 : BetaIrreducible17Modes.m4780.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  (BetaIrreducible17Rows8.span4780.append BetaIrreducible17Rows9.span4780)

theorem complete3322 : BetaIrreducible17Modes.m3322.Ranked models[3]! BetaPrefixes.p331 0 136 :=
  ((BetaIrreducible17Rows9.span3322.append BetaIrreducible17Rows10.span3322).append (BetaIrreducible17Rows11.span3322.append (BetaIrreducible17Rows12.span3322.append BetaIrreducible17Rows13.span3322)))


end Seven.GateBits.BetaIrreducible17Book
