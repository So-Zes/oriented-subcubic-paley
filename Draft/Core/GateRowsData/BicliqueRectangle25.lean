module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F25

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x668ec709a06c2c, 0x604e6609d4a017, 0x695024f1804002, 0x622c9329247427,
   0x622c93d1d8a027, 0x1813517481339807605, 0x668d734164762c, 0x68cd7499bc2c07,
   0xd2218e656a993c24, 0xc75ac993791c6816, 0x6831660ac8ca24, 0x54269341747a27]

def area0 : Nat := 0x35ec36a84340a2308c6f9bdfc37f108c08635fe17f31fc00016f44bc0a28149110410e0000451040400006784ff0a281af

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6751064290a024, 0xd2242df562607a08, 0xd09f46f2e8d82e15, 0x604e664220c020,
   0x6750c842e46c2e, 0xd125ae06b9e0ba27, 0xccd4879399385c10, 0xbb9b4ca55a68682c,
   0xcadaeab471a09c2c, 0xcf5f69d44110401f, 0x6691864ab91250, 0x694e3531bc7a2e]

def area1 : Nat := 0x2104a2084911d23a84004878202653100d00000000a5a4c3090c3fb040406006d04400c2018611881b008043480000241

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a11b6ba68d05d, 0x678ca5ca990e10, 0x5f4a1379384e1c, 0x5be9e45200c001,
   0x650c9379405c16, 0xca9be88300400803, 0xc5950921a8a82c02, 0xcd620cf612786c32,
   0xd09e6893d1645814, 0xc4dbea64f130480d, 0xc59ca6f1a0b82c01, 0xce992762809c2e04]

def area2 : Nat := 0x4c319440a414d402317fc6c702d011404406db04e410c00008400000cc2212049512548400000edf00000050654410

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x66b01441e4c017, 0x68b417a1a86c17, 0x594b9531e8a224, 0x674c94d2488216,
   0x5bea6441946408, 0x694b3391bc6c10, 0x66cd74e9a09c27, 0x626df4f1107202,
   0x66b136eb08c832, 0x69116611bc6417, 0xd59f0eb649aca027, 0xc05b8af341648206]

def area3 : Nat := 0x61009006b0000111010c10e000000004340204092000000012c8acc10e4aec21c8004290c26823f0a40104400010848cc

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd19d8ca4d1345801]

def area4 : Nat := 0x20400000000010400000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F25

namespace Seven.GateStar.Bank

theorem r001014421 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs421F.fits Hubs001N.sound Hubs014F.sound Hubs421F.sound true 2 Joint.F25.selected Joint.F25.complete

end Seven.GateStar.Bank
