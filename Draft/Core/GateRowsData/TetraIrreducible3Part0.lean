module

public import Draft.Core.GateRowsData.TetraIrreducible3Rows0
public import Draft.Core.GateRowsData.TetraIrreducible3Rows1

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.TetraIrreducible3Book

theorem complete610 : TetraIrreducible3Modes.m610.Ranked models[0]! TetraPrefixes.p12 0 34 :=
  (TetraIrreducible3Rows0.span610.append TetraIrreducible3Rows1.span610)

theorem complete615 : TetraIrreducible3Modes.m615.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible3Rows1.span615

theorem complete616 : TetraIrreducible3Modes.m616.Ranked models[0]! TetraPrefixes.p11 0 12 :=
  TetraIrreducible3Rows1.span616

theorem complete625 : TetraIrreducible3Modes.m625.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible3Rows1.span625

theorem complete631 : TetraIrreducible3Modes.m631.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible3Rows1.span631

theorem complete661 : TetraIrreducible3Modes.m661.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  TetraIrreducible3Rows1.span661


end Seven.GateBits.TetraIrreducible3Book
