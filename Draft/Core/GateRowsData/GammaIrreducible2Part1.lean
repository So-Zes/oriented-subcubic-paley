module

public import Draft.Core.GateRowsData.GammaIrreducible2Rows3
public import Draft.Core.GateRowsData.GammaIrreducible2Rows4

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible2Book

theorem complete370 : GammaIrreducible2Modes.m370.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible2Rows3.span370

theorem complete372 : GammaIrreducible2Modes.m372.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible2Rows3.span372

theorem complete380 : GammaIrreducible2Modes.m380.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible2Rows4.span380

theorem complete382 : GammaIrreducible2Modes.m382.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible2Rows4.span382


end Seven.GateBits.GammaIrreducible2Book
