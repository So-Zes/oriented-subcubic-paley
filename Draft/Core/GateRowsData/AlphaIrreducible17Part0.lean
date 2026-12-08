import Draft.Core.GateRowsData.AlphaIrreducible17Rows0
import Draft.Core.GateRowsData.AlphaIrreducible17Rows1
import Draft.Core.GateRowsData.AlphaIrreducible17Rows2
import Draft.Core.GateRowsData.AlphaIrreducible17Rows3
import Draft.Core.GateRowsData.AlphaIrreducible17Rows4
import Draft.Core.GateRowsData.AlphaIrreducible17Rows5
import Draft.Core.GateRowsData.AlphaIrreducible17Rows6
import Draft.Core.GateRowsData.AlphaIrreducible17Rows7

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible17Book

theorem complete1656 : AlphaIrreducible17Modes.m1656.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible17Rows0.span1656

theorem complete1787 : AlphaIrreducible17Modes.m1787.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible17Rows0.span1787.append AlphaIrreducible17Rows1.span1787)

theorem complete1789 : AlphaIrreducible17Modes.m1789.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible17Rows1.span1789

theorem complete1795 : AlphaIrreducible17Modes.m1795.Ranked models[1]! AlphaPrefixes.p311 0 136 :=
  ((AlphaIrreducible17Rows1.span1795.append (AlphaIrreducible17Rows2.span1795.append AlphaIrreducible17Rows3.span1795)).append (AlphaIrreducible17Rows4.span1795.append (AlphaIrreducible17Rows5.span1795.append AlphaIrreducible17Rows6.span1795)))

theorem complete1797 : AlphaIrreducible17Modes.m1797.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible17Rows6.span1797.append AlphaIrreducible17Rows7.span1797)

theorem complete1803 : AlphaIrreducible17Modes.m1803.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible17Rows7.span1803


end Seven.GateBits.AlphaIrreducible17Book
