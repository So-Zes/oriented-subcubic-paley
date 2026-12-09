module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs251FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F17

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs251F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a9465cce24c9d47616, 0x3528db8990a9409d42601, 0x1aa4ae38e3571d4d03f, 0x1aacf632e26f9d47c1f,
   0x3558e40dc075359607603, 0x1aa46de0ae388f0421e, 0x1a9471a2ae408f06402, 0x1a54e646e5551c4780d]

def area0 : Nat := 0xb0412002408fb0c129a60be4000000000084b4000094c0bc31a043022408f80211087c254000000000000010968278c79

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x32a8b3c5c8aa3a9683e05, 0x1aa45218e25b9c47613, 0x197c71c28c3b0fc0a04, 0x1aa3e1d6aa3f1d4b214,
   0x1aa405c4b7488ec2603, 0x1a24722af0541c47805, 0x3558db99287e390f80a02, 0x19ec65c4c1501d8781f]

def area1 : Nat := 0x9010122104240a10dc440b484000000000031c800004a000047ba0ac04c704a0014000040000000000008130000058704e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1aabe1cea93f1382800, 0x1aac65c4d7501a89804, 0x1a946dc0963c0e02800, 0x1aa51a38cb571cc9a05,
   0x3547b38d3a7c2d0e41a03, 0x34a913552a833b1c87c13, 0x191c6dc6aa3a980780d, 0x1aa38d6eae441c47c13]

def area2 : Nat := 0x8413080cb0301401800000000000000000203800005a036810006280a1038a1a80000000000022082290000369

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1aac6dc4b2549d07024, 0x1aa4b236e36eaa4b413, 0x1aac71e2aa4b21cea0d, 0x19648dc6b83a8f05a0d,
   0x197c65c68c318fc7c06, 0x34b91b955a80388dc1a01, 0xd5232e24e8fc7a06, 0x1aa4ea36f3579cc7805]

def area3 : Nat := 0x6d6800008600008c5704e008000000000004d7800000020120d80368000010800004200124000000010c04400000940000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1aac71a2a9389908804, 0x1a954238e3571c4e03d, 0x1aa431c4b7398f80c01, 0x1a548dc6aa388f40803,
   0x1aac7210e0571c4742e, 0x1a94ce36e1571c07817, 0x1a946dc8ae521c07822, 0x1aac65c0aa391144606]

def area4 : Nat := 0x104122504400c6098453000000000000000000000104153f01900fe00000be535208a120c000000049600000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1aad2238e0571c4720c, 0x1aac6e02e2549c87011, 0x1aa4ea36e2559c49406, 0x1a94f61ce65b99c7c13,
   0x19ac59ccb8468f05c13, 0x194471c6ae490fc1e00, 0x19546de0ae389604204, 0x1aa46de0c958190b046]

def area5 : Nat := 0x634402082602088014401420400000000000000000c364a4810e002000404eb12500004004000000000010080004004000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x194c8dc6e238964260d, 0x1a7c8dc696389641a05, 0x17b38d70911e0b41a06, 0x1a548e36e254994c00d,
   0x1a5cca32e2489c48a03, 0x19ec598ebe3a9683e10, 0x1aabd9c6aa3a968760d, 0x19d48994b8468f06413]

def area6 : Nat := 0x1a487900000002010ad32024000000000028b40b721e4000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x194c8de2e25bac8e20d, 0x34495465e0e3340f42801, 0x34b90421ca9e399302e08, 0x354a9471d8e6571c46413]

def area7 : Nat := 0x110000000000002100000080000000000002100000000000400000000000120000002000000000000004020000120c090

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7)))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F17

namespace Seven.GateStar.Bank

theorem r001014251 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨2,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs251F.fits Hubs001N.sound Hubs014F.sound Hubs251F.sound true 1 Joint.F17.selected Joint.F17.complete

end Seven.GateStar.Bank
