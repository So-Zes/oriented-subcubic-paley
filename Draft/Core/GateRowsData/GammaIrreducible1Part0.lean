module

public import Draft.Core.GateRowsData.GammaIrreducible1Rows0
public import Draft.Core.GateRowsData.GammaIrreducible1Rows1

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible1Book

theorem complete316 : GammaIrreducible1Modes.m316.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible1Rows0.span316

theorem complete318 : GammaIrreducible1Modes.m318.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible1Rows0.span318

theorem complete332 : GammaIrreducible1Modes.m332.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible1Rows0.span332

theorem complete337 : GammaIrreducible1Modes.m337.Ranked models[2]! GammaPrefixes.p3 0 2 :=
  GammaIrreducible1Rows0.span337

theorem complete338 : GammaIrreducible1Modes.m338.Ranked models[2]! GammaPrefixes.p32 0 34 :=
  (GammaIrreducible1Rows0.span338.append GammaIrreducible1Rows1.span338)

theorem complete340 : GammaIrreducible1Modes.m340.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible1Rows1.span340


end Seven.GateBits.GammaIrreducible1Book
