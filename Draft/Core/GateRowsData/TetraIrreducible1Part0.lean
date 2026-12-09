module

public import Draft.Core.GateRowsData.TetraIrreducible1Rows0
public import Draft.Core.GateRowsData.TetraIrreducible1Rows1
public import Draft.Core.GateRowsData.TetraIrreducible1Rows2
public import Draft.Core.GateRowsData.TetraIrreducible1Rows3
public import Draft.Core.GateRowsData.TetraIrreducible1Rows4
public import Draft.Core.GateRowsData.TetraIrreducible1Rows5

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.TetraIrreducible1Book

theorem complete341 : TetraIrreducible1Modes.m341.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible1Rows0.span341

theorem complete347 : TetraIrreducible1Modes.m347.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible1Rows0.span347

theorem complete368 : TetraIrreducible1Modes.m368.Ranked models[0]! TetraPrefixes.p22 0 115 :=
  ((TetraIrreducible1Rows0.span368.append TetraIrreducible1Rows1.span368).append (TetraIrreducible1Rows2.span368.append TetraIrreducible1Rows3.span368))

theorem complete374 : TetraIrreducible1Modes.m374.Ranked models[0]! TetraPrefixes.p21 0 34 :=
  (TetraIrreducible1Rows3.span374.append (TetraIrreducible1Rows4.span374.append TetraIrreducible1Rows5.span374))

theorem complete383 : TetraIrreducible1Modes.m383.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible1Rows5.span383

theorem complete389 : TetraIrreducible1Modes.m389.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible1Rows5.span389


end Seven.GateBits.TetraIrreducible1Book
