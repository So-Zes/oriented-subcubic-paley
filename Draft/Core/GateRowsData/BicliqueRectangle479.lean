module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs231FSound
public import Draft.Core.GateRowsData.Hubs450FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F479

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs231F.chart Hubs450F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2e53285c1802, 0x19ac79ca8d, 0x19a20cee36, 0x19ac818eac,
   0x1a83851201, 0x1a8c4ce63b, 0x175b293473, 0x1a29d84801,
   0x1709d0ca3d, 0x18d3993c76, 0x18c385b42c, 0x1a643cde45]

def area0 : Nat := 0x332e000396c0002f6a880b6d9d09700cfffc008dd758d67a3dce70003def0001e7fed17dbb9404000f7675b8ffee1015f7ff2e000137d0023e7bff9e5b9b41400016d65b8bfe0ff5fffffefc033fefd6e3dffe71e8220003d35fdfcca4e4b7f7ff9cea21fcdffff0003f7ff4fca2a0002030f7b6ca57ffffff34440005697ffff39777fdb6dffba887fb15fd4440dffeffec424000f4d7bfd2213feffffc0000002022e10c00053c6292

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19a1bca850, 0x1a2ba59c17, 0x1a9c59aeba, 0x188bb99c65,
   0x18f3942e04, 0x195aa0de24, 0x165268a845, 0x1a82248e3a,
   0x1a644190c2, 0x1a13398c17, 0x165220220c, 0x18c3691c74]

def area1 : Nat := 0x279ec433e32908b29eea796501083f96fff1d707fd0b6c2969eb60001e700803e727ffaffeb088494fef8000d352ffe8eeaeba6a5033808402948eeb7fe0259104b7f0000601273adffa7ba0a43ffc90897f09efb71dcc54000c846f1fdf7dbc64c200000000a9a3c6b6db6f1a60b90040006e6ae9fbcec000ba2e6130001e59fb7fedb6e1b31b984c000ddef70dfdf71051005611000040100000000000411100400036ee49bf7fdbc4

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1761bc2e05, 0x19e4793a50, 0x170b28e63a, 0x188bc0e86f,
   0x1a2250ec24, 0x175b85505d, 0x1a135d1270, 0x191b959488,
   0x1a23f0ec2e, 0x1a95318417, 0x181b94c817, 0x19d4855a6f]

def area2 : Nat := 0xfbefbfbf4a7ac7c003b39fdafc030807b29e338000fffe4029aeceeb00019ce0003fde2587ffb9004400fd640007fec002df6fefb5007f930001f312da6f2bb7c792bf8ac000f4adb69f7cfffb0003fff0003bee040f7058a6b1958404000a8609087004000cb4d882b8c56d316d2c0300032110003e3190056111a4c210ff6d6110001ed3aaea3118861e51fc440007b4c0000004000f67c0010801c03f41f987886208a6a584b0f94f5bf

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x18835cec2e, 0x1731d07436, 0x19a1e0a03a, 0x1899bc6c29,
   0x1a2b28480c]

def area3 : Nat := 0xc007001000341100000005041c01700525040440000000c1170055314941f7100000002da40000000000db400000001410c027001000308300000003c24000926400096e40000000309ce2f39b000339b00000000846f0b0003109ee1e401fc3c0000008000c42588600000000002e0b00000002208000ba2c000b00c00000004001003d0f000200858461088a6800010400000000000c42639b00037150000000000000022084001250000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,3,1⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,3,1⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F479

namespace Seven.GateStar.Bank

theorem r001231450 : AllLabels ⟨0,0,1⟩ ⟨2,3,1⟩ ⟨4,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs231F.fits Hubs450F.fits Hubs001N.sound Hubs231F.sound Hubs450F.sound true 0 Joint.F479.selected Joint.F479.complete

end Seven.GateStar.Bank
