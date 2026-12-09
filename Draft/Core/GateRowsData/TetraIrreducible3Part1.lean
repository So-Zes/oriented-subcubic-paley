module

public import Draft.Core.GateRowsData.TetraIrreducible3Rows1
public import Draft.Core.GateRowsData.TetraIrreducible3Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.TetraIrreducible3Book

theorem complete687 : TetraIrreducible3Modes.m687.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible3Rows1.span687

theorem complete688 : TetraIrreducible3Modes.m688.Ranked models[0]! TetraPrefixes.p11 0 12 :=
  (TetraIrreducible3Rows1.span688.append TetraIrreducible3Rows2.span688)


end Seven.GateBits.TetraIrreducible3Book
