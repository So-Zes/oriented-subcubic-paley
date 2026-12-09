module

public import Draft.Core.GateRowsData.AlphaIrreducible10Rows0
public import Draft.Core.GateRowsData.AlphaIrreducible10Rows1

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.AlphaIrreducible10Book

theorem complete920 : AlphaIrreducible10Modes.m920.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible10Rows0.span920

theorem complete922 : AlphaIrreducible10Modes.m922.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible10Rows0.span922

theorem complete924 : AlphaIrreducible10Modes.m924.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible10Rows0.span924

theorem complete928 : AlphaIrreducible10Modes.m928.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  AlphaIrreducible10Rows0.span928

theorem complete930 : AlphaIrreducible10Modes.m930.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  (AlphaIrreducible10Rows0.span930.append AlphaIrreducible10Rows1.span930)

theorem complete936 : AlphaIrreducible10Modes.m936.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  AlphaIrreducible10Rows1.span936


end Seven.GateBits.AlphaIrreducible10Book
