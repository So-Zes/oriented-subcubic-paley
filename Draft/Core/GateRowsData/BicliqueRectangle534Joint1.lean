module

public import Draft.Core.GateRowsData.BicliqueRectangle534Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F534

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs5 : List Nat :=
  [0x804c94a6aab80860, 0x8056f134e8a5ba60, 0x8d85b1a6394448a6, 0x6810d29c64c8c1, 0x430ca9a99626c1, 0x4e31b5221dba60, 0x47955809710edf, 0x5c4aea4374b888]

def area5 : Nat := 0x82c805008001100000002ff802509c49b404adbd70e69169

theorem checked5 : Covered area5 :=
  Masks.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x60ce232d4604a6, 0x834794a033563860, 0x84ce30c0294d5288, 0x8a02e01aa94d5288, 0x808d718648f94827, 0x8049d503438e022c, 0x805aca81a1d69016, 0x674a9011cdba60]

def area6 : Nat := 0xb0af14d00016710000000000114618c1250a02a10c3088001000110c84a8000308100051588000480c3044350048468000

theorem checked6 : Covered area6 :=
  Masks.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x53b1c008f50edf, 0x62d5202398b888, 0x8145adfa6458c8c1, 0x81030028d9baa4df, 0x40d5489ab4b888, 0x409477e1394827, 0x404a7a135a022c, 0x402ff509ae9016]

def area7 : Nat := 0x306750f5050916e00c108806980080000948650000000f0000651a0acc140028247896c000

theorem checked7 : Covered area7 :=
  Masks.packed hubs7 (by decide +kernel)

def hubs8 : List Nat :=
  [0x9909c3872c727434, 0x9898c9a8b1c55c34, 0x40ed62ed08de16, 0x8e05034509ae9016, 0x8d836c97e1394827, 0x446e57e1394827, 0x4346e89b7d7c88, 0x69aaa9ac79ba60]

def area8 : Nat := 0x939e0ab00014fb0000000916a4eb1080000936640090884e10000000000000006700940000000004001000002950860000

theorem checked8 : Covered area8 :=
  Masks.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x452539aa221c60, 0x4dcaea519626c1, 0x80a04d51ec64c8c1, 0x8912a9d9a8a5ba60, 0x4aac453b8e022c, 0x5cf016ba84a027, 0x48ca428508de16, 0x52a627f9d69016]

def area9 : Nat := 0x10e004800000000000004000006200110d6003209c104141530880040b38000001c240000000420809260000806061ca0b

theorem checked9 : Covered area9 :=
  Masks.packed hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F534
