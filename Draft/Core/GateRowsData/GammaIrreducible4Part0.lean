module

public import Draft.Core.GateRowsData.GammaIrreducible4Rows0
public import Draft.Core.GateRowsData.GammaIrreducible4Rows1

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible4Book

theorem complete434 : GammaIrreducible4Modes.m434.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible4Rows0.span434

theorem complete436 : GammaIrreducible4Modes.m436.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible4Rows0.span436

theorem complete438 : GammaIrreducible4Modes.m438.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible4Rows0.span438

theorem complete442 : GammaIrreducible4Modes.m442.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible4Rows0.span442

theorem complete444 : GammaIrreducible4Modes.m444.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  (GammaIrreducible4Rows0.span444.append GammaIrreducible4Rows1.span444)

theorem complete450 : GammaIrreducible4Modes.m450.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible4Rows1.span450


end Seven.GateBits.GammaIrreducible4Book
