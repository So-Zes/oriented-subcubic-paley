module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F536

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs440F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5dca74b1ac9c35, 0x6911680b710e40, 0x690d6642386418, 0x6913a67a91145c,
   0x5f4a44b1e4aa30, 0x68f194b1ac400e, 0x690d6470f4380a, 0x301792909c07,
   0x602dd522750061, 0x5cca43591c420e, 0x653196ea99005c, 0xcea0296409547802]

def area0 : Nat := 0x966d5df0009441024a41900015cf01890d3926659c062a591066c086908c0940000000d7fe08cd3c15f5128b0cf92e8511

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd21d29640910642e, 0xcb23cc8601e44013, 0x33a7d3750e40, 0x602eb399382807,
   0x6a10875b196468, 0xd2df6d5371445a08, 0x6691c4b1385807, 0x602d655254aa1c,
   0xcea48ba5b9e4a049, 0xcce34f24b1102202, 0xcd25916759f45404, 0x33a80a750055]

def area1 : Nat := 0x800400010844b40020558049800016b45b800000401082003000051405a0136200c10d0100d6b169c01214305540408083

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x590a4359908e28, 0x690d64a91c5423, 0x6590171200aa2d, 0x68324763216455,
   0x690dd4b2208013, 0x5f4cf439004404, 0x690eb692c91c39, 0x6751547194ae15,
   0xc59e8ca521e41604, 0xd21e49d2c8d81e01, 0xcf210d1602450e20, 0xc0dfaf375990ae4e]

def area2 : Nat := 0xa08a10904a0420155500f12741600080d74a48a12f24a8000108210d00004350ca00820000040021824004a210c1084010

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x348521acaa0e, 0x34880b58f21c, 0x32c67a750e5c, 0x602eb321386430,
   0x6a3016ea910006, 0x6911a67a90b805, 0x68f2c6b1acc654, 0x610fa6b2acc81c,
   0x6751679188aa02, 0x680f24e9d8aa36, 0x610ff75988ba1c, 0xd2df6b5469b85a04]

def area3 : Nat := 0x1496041021a75f000009400020499d4425000a02d4121f18d00008420000000110140800208466181c5810a54041088458

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xcf67916792e5246f, 0xd3e42ea6eac88808, 0xcce1eba409709810, 0xd29f4f263a042e13]

def area4 : Nat := 0x24010c021026800000d009a001002100000008001

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F536

namespace Seven.GateStar.Bank

theorem r001440151 : AllLabels ⟨0,0,1⟩ ⟨4,4,0⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs440F.fits Hubs151F.fits Hubs001N.sound Hubs440F.sound Hubs151F.sound true 1 Joint.F536.selected Joint.F536.complete

end Seven.GateStar.Bank
