module

public import Draft.Core.GateRowsData.AlphaIrreducible1Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible1Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible1Rows2
public import Draft.Core.GateRowsData.AlphaIrreducible1Rows3

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible1Book

theorem complete316 : AlphaIrreducible1Modes.m316.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible1Rows0.span316

theorem complete318 : AlphaIrreducible1Modes.m318.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible1Rows0.span318

theorem complete341 : AlphaIrreducible1Modes.m341.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible1Rows0.span341.append AlphaIrreducible1Rows1.span341)

theorem complete347 : AlphaIrreducible1Modes.m347.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible1Rows1.span347.append AlphaIrreducible1Rows2.span347)

theorem complete349 : AlphaIrreducible1Modes.m349.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible1Rows2.span349

theorem complete359 : AlphaIrreducible1Modes.m359.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible1Rows2.span359.append AlphaIrreducible1Rows3.span359)


end Seven.GateBits.AlphaIrreducible1Book
