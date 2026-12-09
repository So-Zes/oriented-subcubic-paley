module

public import Draft.Core.GateRowsData.AlphaIrreducible0Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible0Rows1
public import Draft.Core.GateRowsData.AlphaIrreducible0Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible0Book

theorem complete260 : AlphaIrreducible0Modes.m260.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible0Rows0.span260

theorem complete268 : AlphaIrreducible0Modes.m268.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible0Rows0.span268

theorem complete278 : AlphaIrreducible0Modes.m278.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible0Rows0.span278

theorem complete284 : AlphaIrreducible0Modes.m284.Ranked models[1]! AlphaPrefixes.p32 0 34 :=
  (AlphaIrreducible0Rows0.span284.append AlphaIrreducible0Rows1.span284)

theorem complete286 : AlphaIrreducible0Modes.m286.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible0Rows1.span286

theorem complete292 : AlphaIrreducible0Modes.m292.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible0Rows1.span292.append AlphaIrreducible0Rows2.span292)


end Seven.GateBits.AlphaIrreducible0Book
