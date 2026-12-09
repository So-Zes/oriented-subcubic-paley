module

public import Draft.Core.GateRowsData.AlphaIrreducible4Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible4Rows1

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible4Book

theorem complete444 : AlphaIrreducible4Modes.m444.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible4Rows0.span444

theorem complete450 : AlphaIrreducible4Modes.m450.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible4Rows0.span450

theorem complete460 : AlphaIrreducible4Modes.m460.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible4Rows0.span460

theorem complete462 : AlphaIrreducible4Modes.m462.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible4Rows0.span462

theorem complete468 : AlphaIrreducible4Modes.m468.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible4Rows0.span468

theorem complete581 : AlphaIrreducible4Modes.m581.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible4Rows0.span581.append AlphaIrreducible4Rows1.span581)


end Seven.GateBits.AlphaIrreducible4Book
