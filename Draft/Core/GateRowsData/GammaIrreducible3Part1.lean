module

public import Draft.Core.GateRowsData.GammaIrreducible3Rows0
public import Draft.Core.GateRowsData.GammaIrreducible3Rows1

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible3Book

theorem complete418 : GammaIrreducible3Modes.m418.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  (GammaIrreducible3Rows0.span418.append GammaIrreducible3Rows1.span418)

theorem complete420 : GammaIrreducible3Modes.m420.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible3Rows1.span420

theorem complete424 : GammaIrreducible3Modes.m424.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible3Rows1.span424

theorem complete426 : GammaIrreducible3Modes.m426.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible3Rows1.span426


end Seven.GateBits.GammaIrreducible3Book
