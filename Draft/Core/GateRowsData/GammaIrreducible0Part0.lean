module

public import Draft.Core.GateRowsData.GammaIrreducible0Rows0
public import Draft.Core.GateRowsData.GammaIrreducible0Rows1
public import Draft.Core.GateRowsData.GammaIrreducible0Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible0Book

theorem complete260 : GammaIrreducible0Modes.m260.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible0Rows0.span260

theorem complete268 : GammaIrreducible0Modes.m268.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible0Rows0.span268

theorem complete278 : GammaIrreducible0Modes.m278.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible0Rows0.span278

theorem complete284 : GammaIrreducible0Modes.m284.Ranked models[2]! GammaPrefixes.p32 0 34 :=
  (GammaIrreducible0Rows0.span284.append GammaIrreducible0Rows1.span284)

theorem complete286 : GammaIrreducible0Modes.m286.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible0Rows1.span286

theorem complete292 : GammaIrreducible0Modes.m292.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  (GammaIrreducible0Rows1.span292.append GammaIrreducible0Rows2.span292)


end Seven.GateBits.GammaIrreducible0Book
