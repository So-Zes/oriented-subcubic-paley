module

public import Draft.Core.GateRowsData.BicliqueRectangle584Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F584

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0xca1e2b333950220b, 0xc058cac218c45410, 0xd4634dc391b4b413, 0xd19f2ee52a64f862,
   0xcd9faf966a344a0d, 0xca99a923f9244201, 0xca1e2af429481602, 0xc99e8b33510c5006,
   0xd4df2e9569d04014, 0xc9a3ab33f9a86a10, 0xbf9cedd599184a14, 0xd0e3c8a389a0860a]

def area12 : Nat := 0x10c0000000000018c4000020000000001a218400000000000000000000000000000000000000000000000000000000000080040880000400000000000000001004000800400002010040380001000000000000200200000000000000800000000041

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

def hubs13 : List Nat :=
  [0xbf9c4dc64ab4fe14, 0xd4d9aa5308f06821, 0xd19e2d452a147a1e, 0xca99aab458e43214,
   0xd59ecde3910c5621, 0xc75c8953f9784a0a, 0xcc624dc4e1c4b42d, 0xce208e24e1f0c229,
   0xce224f158a28781a]

def area13 : Nat := 0x41080000000000000000000000000000000210c41104b0018608a0124009000000801010c00002088128347e

theorem checked13 : Covered area13 :=
  Masks.Cover.packed hubs13 (by decide +kernel)

end Seven.GateStar.Joint.F584
