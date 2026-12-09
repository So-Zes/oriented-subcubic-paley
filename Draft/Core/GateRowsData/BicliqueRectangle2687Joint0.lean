module

public import Draft.Core.GateRowsData.BicliqueRectangle2687Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2687

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc15d8b74fa7520471b8883218, 0x33986bedbecc5ca38dc51, 0x67d3375b15628f2f928501d, 0x689317933546a232930501d,
   0x61b0879351626a260d0501d, 0x69cf85f2e93679351843410, 0x6973c9b435e4d44ca285a20, 0x657218ac39b8c32a9445208]

def area0 : Nat := 0x1688000000200000000000001412000000080000210104480

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x608cf64ae546823c8d8601d, 0x66afb5ca40f26e288cc600a, 0x697156e35d308d379849040, 0x6530e74b5d369045200c250,
   0x66cfb743719ebe451bca04a, 0xd3998c14ca411079248c04010, 0xcea2af7762e5368f3c98c6012, 0xcda26fb4d9e8c055218c05009]

def area1 : Nat := 0x104400006000000000000000a001c000000000000000007e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd0e6ccf5ca1cce611905c1e0b, 0xd062afe6eb1d1464200b83c0f, 0xc91b8c852a6d005c1b8903c0b, 0xd3a5115619b0904013068200b,
   0xd3a1af96c26d208016880360f, 0xcda1ae867b0d2852178a43c08, 0xce64b0d652e9629b46a20500b, 0xce6670d62b054661288c05008]

def area2 : Nat := 0x2100000000000000000000000840018a142418900

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xbf58ea34c228c255288b4581b, 0xcd6290576371988b3c8cc600b, 0xd221b057929d2e953d9a86028, 0xd1a20fd63a290261208ac4a17,
   0xcbe2b0d7a3a9768f3e92c8032, 0xcf212fb763513a8e451b0b851, 0x65f1782375b8d6410d86026, 0x60ecc58a7cca612e138501b]

def area3 : Nat := 0x200000000000480000d8200000000000180004405000040000200000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

end Seven.GateStar.Joint.F2687
