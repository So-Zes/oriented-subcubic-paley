import Draft.Core.GateRowsData.GammaIrreducible7Rows3
import Draft.Core.GateRowsData.GammaIrreducible7Rows4

/-! # Consecutive ranks of the checked scalar prefixes -/

namespace Seven.GateBits.GammaIrreducible7Book

theorem complete1144 : GammaIrreducible7Modes.m1144.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible7Rows3.span1144

theorem complete1146 : GammaIrreducible7Modes.m1146.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  GammaIrreducible7Rows3.span1146

theorem complete1162 : GammaIrreducible7Modes.m1162.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  (GammaIrreducible7Rows3.span1162.append GammaIrreducible7Rows4.span1162)


end Seven.GateBits.GammaIrreducible7Book
