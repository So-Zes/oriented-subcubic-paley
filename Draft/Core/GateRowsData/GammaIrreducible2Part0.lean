module

public import Draft.Core.GateRowsData.GammaIrreducible2Rows0
public import Draft.Core.GateRowsData.GammaIrreducible2Rows1
public import Draft.Core.GateRowsData.GammaIrreducible2Rows2
public import Draft.Core.GateRowsData.GammaIrreducible2Rows3

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible2Book

theorem complete358 : GammaIrreducible2Modes.m358.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible2Rows0.span358

theorem complete361 : GammaIrreducible2Modes.m361.Ranked models[2]! GammaPrefixes.p3 0 2 :=
  GammaIrreducible2Rows0.span361

theorem complete362 : GammaIrreducible2Modes.m362.Ranked models[2]! GammaPrefixes.p32 0 34 :=
  (GammaIrreducible2Rows0.span362.append GammaIrreducible2Rows1.span362)

theorem complete363 : GammaIrreducible2Modes.m363.Ranked models[2]! GammaPrefixes.p3 0 2 :=
  GammaIrreducible2Rows1.span363

theorem complete364 : GammaIrreducible2Modes.m364.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  (GammaIrreducible2Rows1.span364.append GammaIrreducible2Rows2.span364)

theorem complete366 : GammaIrreducible2Modes.m366.Ranked models[2]! GammaPrefixes.p32 0 34 :=
  (GammaIrreducible2Rows2.span366.append GammaIrreducible2Rows3.span366)


end Seven.GateBits.GammaIrreducible2Book
