module

public import Draft.Core.GateRowsData.TetraIrreducible1Rows5
public import Draft.Core.GateRowsData.TetraIrreducible1Rows6
public import Draft.Core.GateRowsData.TetraIrreducible1Rows7

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.TetraIrreducible1Book

theorem complete394 : TetraIrreducible1Modes.m394.Ranked models[0]! TetraPrefixes.p12 0 34 :=
  (TetraIrreducible1Rows5.span394.append TetraIrreducible1Rows6.span394)

theorem complete400 : TetraIrreducible1Modes.m400.Ranked models[0]! TetraPrefixes.p11 0 12 :=
  TetraIrreducible1Rows6.span400

theorem complete419 : TetraIrreducible1Modes.m419.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible1Rows6.span419

theorem complete446 : TetraIrreducible1Modes.m446.Ranked models[0]! TetraPrefixes.p21 0 34 :=
  (TetraIrreducible1Rows6.span446.append TetraIrreducible1Rows7.span446)


end Seven.GateBits.TetraIrreducible1Book
