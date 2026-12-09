module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1850

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs344F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a8e8531a0a043, 0x6ab036f93c4821, 0x68afb4d1206827, 0x636da579c0da60,
   0x65311743254c2c, 0x6790c81b05104f, 0x668d14c2402c04, 0x68b0274299202c,
   0x6a5026bb513488, 0x620e261194620f, 0x68b023a93c5024, 0x694f46fabcc017]

def area0 : Nat := 0x5e80660410bfe0000abe27380002018afc3af825215eff7f22c000000008f00025c7fbbbc20071d8820e9340003bfc001

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x695216fb055e6d, 0x68aa9379104008, 0x66caa381bca027, 0xd4204e3381645c0b,
   0x66cc3551947e27, 0xd1626f3608e0480b, 0xd1687026995c5c0a, 0x68af36fa68d048,
   0x632ca62268ae2c, 0x66b0257a40ae30, 0x65b1374298fa28, 0x632d74d940702c]

def area1 : Nat := 0x4018080400782321dd101ca5c08000028d725a80004b5d9290000000000339d10f80000819651008200010f8435495d760

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xca2311174298c016, 0xcda4ce33c0d81601, 0xd569d035d1e84217, 0xcd232d1619403204,
   0xd1634f3740e06024, 0xcd618dc449d8c24f, 0x636af369802e0a, 0x65ad3572205c14,
   0x68b19649fcde48, 0x622d74a9f4a227, 0x68b026b90c701e, 0x68b0379a789018]

def area2 : Nat := 0xa3280200000126231ad7f04808e60400802c006d7fa608042000000049008038422183cd75240000325b862634d842280a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x68b00531e0b430, 0x68b0278288f828, 0x6a9157035cde16, 0x68d217a2bd1424,
   0x5f6e8480d83c13, 0x693156d220e060]

def area3 : Nat := 0x4100000401000002010440001080000000043100004f500000000000410000020000002000000400000000000000f4

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1850

namespace Seven.GateStar.Bank

theorem r013344514 : AllLabels ⟨0,1,3⟩ ⟨3,4,4⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs344F.fits Hubs514F.fits Hubs013N.sound Hubs344F.sound Hubs514F.sound true 1 Joint.F1850.selected Joint.F1850.complete

end Seven.GateStar.Bank
