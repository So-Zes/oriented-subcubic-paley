module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F503

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs243F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3548b390e439, 0x33a7eb90e418, 0x3568eb21889b, 0x34f76320f408,
   0x3368ab708c32, 0x356879c4ca01, 0x19d405c896, 0x3568e9ac5c18,
   0x348642287639, 0x34fa0c75b832, 0x3368ab711430, 0x34e642ed3a80]

def area0 : Nat := 0x2042ffc8001ffe7bdc0000000896fb7f10d2f7b5bf000061020037ffc437fbcfffc0000000842cebb2556fba086000000022197f7c43ffeff6dc0000800a58ffef35bfbfff5f00000002103e7b9125cfff9bc000a9c40003bd0000eb1b2d700006400001fff04209ae96e800018c0000fef6928fff75df000064124a3befc015fef8218000b1c4000ffde004fefefb300006110003ffb4107ef7d9dc000a18c908fcec928efbff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3519d434d459, 0x3568aaacc862, 0x3489fc34d428, 0x33a933b0f432,
   0x31a8b351867a, 0x1a43e93a72, 0x346841ac4015, 0x34f9743d3a51,
   0x3549d43cca39, 0x62ac954a750a7a, 0x34680b506008, 0x2f572b591430]

def area1 : Nat := 0x9158800005ad13000351c804a126201a19ee270000d6bec32905690fdf4c90c000255fcc7c52020092cea27c00096fd35d85de8014f529bf00025a6cd7e023a00b75ba428000d45bf771450802cb6d5a0000151de96c17000022dae1340008fa3bfc04c0000ab6aade5b2b6ffbffc0d4000269b7bfc0028a77aaf06c00002b21a4c12985a6eff409400000860ab90e45b9808306100009a6e09643176df165400000022da0b610c3dbfebfe

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x33e9d4359e32, 0x3488eb913662, 0x3256ea1cf408, 0x3167abd0c849,
   0x34d87b55a830, 0x34f8b35180b3, 0x356713213a24, 0x3487aa08d649,
   0x31d7221d0032, 0x33a87c15806a, 0x316791c87200, 0x3568e391564e]

def area2 : Nat := 0x5514000c94b75c02504405fd55250002252d4e8338982b6da5d5441041015210cb043b5f5411400000005dd020408017fc5d14623000175500006335e5d751104225addfc292984d6d50000000410152608224035d1c6b80000000b4a692427f5d693ff00000000f7f04803887598ff41040000beef92f1efe8030000000210249004903b475846b8188c000949f10e3fcf16f1280410000249a88687b9b5bcde000000003cf01002fe1d62

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3568eaa4d639, 0x33673b21368a, 0x34f6e9a85017, 0x33a99c58e439,
   0x356641c8b840, 0x34e67ae14830, 0x32a7fb98540a]

def area3 : Nat := 0x243120400840002c23fbfc00010010d61a440000000a9a000080000010840000c30f3dc0001000a4a021000010008c60002c3363190c50002c23b2cc000a00ca584b50212b8cea93000242121000000840632b2840005080000639809c9af98c600030024312aea000220e020000052400006ab009408218c6000186000032ce0272a6a0210000c2b10c4631c0848ab8081000184200010c400002080200000eba800069a0098bae0080

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F503

namespace Seven.GateStar.Bank

theorem r001243141 : AllLabels ⟨0,0,1⟩ ⟨2,4,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs243F.fits Hubs141F.fits Hubs001N.sound Hubs243F.sound Hubs141F.sound true 0 Joint.F503.selected Joint.F503.complete

end Seven.GateStar.Bank
