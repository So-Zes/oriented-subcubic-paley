module

public import Draft.Core.GateRowsData.GammaIrreducible5Rows0
public import Draft.Core.GateRowsData.GammaIrreducible5Rows1

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible5Book

theorem complete604 : GammaIrreducible5Modes.m604.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  (GammaIrreducible5Rows0.span604.append GammaIrreducible5Rows1.span604)

theorem complete606 : GammaIrreducible5Modes.m606.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible5Rows1.span606

theorem complete612 : GammaIrreducible5Modes.m612.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible5Rows1.span612

theorem complete622 : GammaIrreducible5Modes.m622.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible5Rows1.span622


end Seven.GateBits.GammaIrreducible5Book
