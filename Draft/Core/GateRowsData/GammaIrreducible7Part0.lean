module

public import Draft.Core.GateRowsData.GammaIrreducible7Rows0
public import Draft.Core.GateRowsData.GammaIrreducible7Rows1
public import Draft.Core.GateRowsData.GammaIrreducible7Rows2
public import Draft.Core.GateRowsData.GammaIrreducible7Rows3

@[expose] public section

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible7Book

theorem complete1068 : GammaIrreducible7Modes.m1068.Ranked models[2]! GammaPrefixes.p32 0 34 :=
  (GammaIrreducible7Rows0.span1068.append GammaIrreducible7Rows1.span1068)

theorem complete1082 : GammaIrreducible7Modes.m1082.Ranked models[2]! GammaPrefixes.p32 0 34 :=
  (GammaIrreducible7Rows1.span1082.append GammaIrreducible7Rows2.span1082)

theorem complete1084 : GammaIrreducible7Modes.m1084.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible7Rows2.span1084

theorem complete1136 : GammaIrreducible7Modes.m1136.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible7Rows2.span1136

theorem complete1138 : GammaIrreducible7Modes.m1138.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  (GammaIrreducible7Rows2.span1138.append GammaIrreducible7Rows3.span1138)

theorem complete1140 : GammaIrreducible7Modes.m1140.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  GammaIrreducible7Rows3.span1140


end Seven.GateBits.GammaIrreducible7Book
