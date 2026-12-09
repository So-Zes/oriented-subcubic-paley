module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F968

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs110F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66b134f0ec461a, 0x6acd5611d89e24, 0x6a91e54a98e050, 0x63d1264a8c5c14,
   0x69f4e6d1d4762e, 0x63cd750970a01a, 0x6aaff6b28ca624, 0x6a519732844e03,
   0x62aa3500d05e24, 0xc75fae23998c5c06, 0xc5184893b1383617, 0x6a3136eb70de03]

def area0 : Nat := 0x42218b34605081424509022858b34205093a6608b0220000168c101050050104105000f08601000058104007c30e98401

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5a8ac43180a007, 0x68efd6aab8d62e, 0x6ab358c334a004, 0x68cad4e0d04821,
   0x684c64f1a86e1a, 0x66d0b731ccba32, 0xd09cc8a4397c2c02, 0xd09cc87398f42c00,
   0x55c8a39970a004, 0x68cc0432087a17, 0x6a2db441bca20e, 0x634df6b9a8be1c]

def area1 : Nat := 0x729408000840840000100021400046150850400000108408000028823a24482e80e981bc06e03b60e402e8249080000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6ab3589a78ec23, 0x636d74e9a4c216, 0x6a6ff6d3091253, 0x580ad3b13c6824,
   0x66b1a63a78c23d, 0x68cda4da207a17, 0x63cdd6ba28be02, 0xc6e26a6378a81c04,
   0xcd9c6da642651260, 0xd31c2d364280c860, 0xa89406d280b04603, 0xc41a6bb3213c5c03]

def area2 : Nat := 0x3c28400000050d08080831000000862800000000000000d0b2c0051824204081820d080000b18002130810000002420190

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xcd628dd3c19c6e2c, 0x5e0ae45170a004, 0x6a5458cb815a6f, 0x6a715732507a17,
   0x68cf3502182e02, 0x628a33e97c4801, 0x6731a6fb1d3c16, 0x69904728f06817,
   0x638c96029c9e24, 0x68918691bc5a01, 0x626c75098ca229, 0x66afc6a19c6a2d]

def area3 : Nat := 0x4100004009826c000300020180204128020401724441000080260011a484108a080820022282000000002080009066001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x63d0f69b24762e, 0x6a74f729b4d017, 0x66b1356228e637, 0x6a31378b114c6f,
   0xd562510711a05c03, 0xc55929c3b0d04804]

def area4 : Nat := 0x2000000200002060089000000000a180000008000000020000000000800000000000000000000000000400128a

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,1,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,1,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F968

namespace Seven.GateStar.Bank

theorem r004110145 : AllLabels ⟨0,0,4⟩ ⟨1,1,0⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs110F.fits Hubs145F.fits Hubs004N.sound Hubs110F.sound Hubs145F.sound true 1 Joint.F968.selected Joint.F968.complete

end Seven.GateStar.Bank
