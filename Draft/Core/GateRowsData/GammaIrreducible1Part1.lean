module

public import Draft.Core.GateRowsData.GammaIrreducible1Rows1
public import Draft.Core.GateRowsData.GammaIrreducible1Rows2
public import Draft.Core.GateRowsData.GammaIrreducible1Rows3

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible1Book

theorem complete346 : GammaIrreducible1Modes.m346.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  (GammaIrreducible1Rows1.span346.append GammaIrreducible1Rows2.span346)

theorem complete348 : GammaIrreducible1Modes.m348.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible1Rows2.span348

theorem complete355 : GammaIrreducible1Modes.m355.Ranked models[2]! GammaPrefixes.p3 0 2 :=
  GammaIrreducible1Rows2.span355

theorem complete356 : GammaIrreducible1Modes.m356.Ranked models[2]! GammaPrefixes.p32 0 34 :=
  (GammaIrreducible1Rows2.span356.append GammaIrreducible1Rows3.span356)


end Seven.GateBits.GammaIrreducible1Book
