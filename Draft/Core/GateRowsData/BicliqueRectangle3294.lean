module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs234NSound
public import Draft.Core.GateRowsData.Hubs343FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3294

def table : Masks.Tables := Masks.Tables.stored Hubs234N.chart Hubs343F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨98,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x32572350f207, 0x356a33acf208, 0x1ab42190b2, 0x2fa659c88e3d,
   0x2f8721e40e02, 0x199c215664, 0x1a0bac721c, 0x33e763ace400,
   0x333792e41c00, 0x196421d647, 0x199bad2c8e, 0x17d2c91c47]

def area0 : Nat := 0xc03400000010e6000000000000004398000000000000030ef0000eff00000008bfc0000a6ebffaffc000000029b00029320000000000000000000000000000000000000000000000000e0bf2ffa08faff8bff9ff00022ffe7de2ffc3bf93fa08fbff0000000000000000000000000000000000000000000000000c037eff00012ff31ff9ff0a6cc7feffebbbf3ffbff0003bffedfce7fedfe97ff5ffe7fd1ff47f51cfd7fc177e7fedfe823

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x324669e82807, 0x31b75b212407, 0x18ebc8c847, 0x32e792ed700e,
   0x34192c35987e, 0x2fa722387200, 0x324719e00e05, 0x199c217232,
   0x33e81badca8e, 0x32b82bb0f408, 0x32575ac48e43, 0x33e833811c55]

def area1 : Nat := 0xd74000613035d0000000000000039400000d740006d75b5d3390000000000000000000000000000000000000000000ce40000000000000000000000000000000000000000000000000dffdff06ff835d4901ffc0d753f0f9cd35d6d74ff059fffff33900000000ce4000000000000000000ce433900000000ce4bbdc000e9fcce40000e508085ee43948ce43392021e9fece50001240b0bc1a4b0bc1b00691240b6bc1a4b0bc1b000013f0

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34175a983801, 0x32c75b98fc39, 0x3339740d7282, 0x3337aba9246a,
   0x3315da38fe47, 0x32c75ae5043f, 0x18433cf25c, 0x33d722e5500e,
   0x32e782ecf410, 0x324719e02007, 0x657005da387634, 0x1a0c216464]

def area2 : Nat := 0x228000022800000000000000000000000000000000228000a53675d00006519d7610d211275d84b4651843694d0002f5d000000000000000000000000000000000000000000000000000000000000000000000063b800002298ee63b80000000000843610d00000000000000000000000000008434000000210da73e5ad233a12dbfb610d2112ded022a12dbfbe94d233a94d3ae2feced746511bd715d3ae3ffd2900651dff4a403ae275d

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x33378ae4ea00, 0x35684390721c, 0x341791b4d40e, 0x18eb588e1c,
   0x17d3c8f440, 0x196421c047, 0x34192c2198b2, 0x356759e4e813,
   0x336973b0801f, 0x3084915c0e01, 0x341759c0d444, 0x33e471543e07]

def area3 : Nat := 0x1f607d800000000000000000000000000001f6000000010e400033fc1b406d0cff16f400063781b400000000a680000a6800000000000000000000000000000000a680000a680003a6ddff77fc1b48209cff36dddff737c0006ffc000000000000015ff57fc00000014ff00015ff000000000001f6000000010e41b473fc5bd06d043916f59fe73fc5bd0000000000000043399f745d400000018ce433917500000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x33b7a2e41e02, 0x3339238c0e04, 0x329759c82608, 0x30479260f201,
   0x33e7939c500f]

def area4 : Nat := 0x1040000000041000000000000000000010904240000000000000010900000000000109040000000001090424000000000050501090000410594c5195d4c0000000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,4⟩ ⟨3,4,3⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,4⟩ ⟨3,4,3⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3294

namespace Seven.GateStar.Bank

theorem r234343414 : AllLabels ⟨2,3,4⟩ ⟨3,4,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs234N.fits Hubs343F.fits Hubs414F.fits Hubs234N.sound Hubs343F.sound Hubs414F.sound false 0 Joint.F3294.selected Joint.F3294.complete

end Seven.GateStar.Bank
