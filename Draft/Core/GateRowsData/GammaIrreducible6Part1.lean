module

public import Draft.Core.GateRowsData.GammaIrreducible6Rows0
public import Draft.Core.GateRowsData.GammaIrreducible6Rows1
public import Draft.Core.GateRowsData.GammaIrreducible6Rows2

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible6Book

theorem complete684 : GammaIrreducible6Modes.m684.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible6Rows0.span684

theorem complete1058 : GammaIrreducible6Modes.m1058.Ranked models[2]! GammaPrefixes.p32 0 34 :=
  (GammaIrreducible6Rows1.span1058.append GammaIrreducible6Rows2.span1058)

theorem complete1060 : GammaIrreducible6Modes.m1060.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible6Rows2.span1060

theorem complete1066 : GammaIrreducible6Modes.m1066.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible6Rows2.span1066


end Seven.GateBits.GammaIrreducible6Book
