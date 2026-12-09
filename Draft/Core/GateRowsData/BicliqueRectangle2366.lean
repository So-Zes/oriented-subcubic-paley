module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs223FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2366

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs344F.chart Hubs223F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5fcf13f90c5608, 0x661065a9244e10, 0x5928c219044a07, 0x2a64a224a016,
   0x63ee7509a0c819, 0x67ccd529a0b410, 0x66b05811783a09, 0x5e29f411689407,
   0x684b64ba08d02b, 0x677277e3319225, 0x58a9f491403a16, 0x3027cb5cba27]

def area0 : Nat := 0x4208c216d0000082e29a660c8c2069039b0242bbe36fc108961c08294d559755ad40302094c3949558756bc4871e7f58f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3206f2e0da52, 0x651025a22c5809, 0x664c85a9ec5812, 0x34c8fc419245,
   0x67f1769a510459, 0x5fca6319586416, 0x65702779144e08, 0x6953e862552242,
   0x33d8ba84d634, 0x690c963a308617, 0x62ed7331244e12, 0x3454a1b4bc16]

def area1 : Nat := 0x231a6fb092818e1ab07391290f4818685311ab0ddf8bf8cc7000110924a8000000009c0000b6a202810802711090000008

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2f96f27d124f, 0x33277ad4cc25, 0x34c863258253, 0x651204f9e89e13,
   0x66ef95e1bc8e2c, 0x62ecd4d1f08625, 0x334862306825, 0x2f96f2989e27,
   0x33f69ae0d85e, 0x33283314ac19, 0x2fc64a10ba15, 0x34364a84b408]

def area2 : Nat := 0x97d4000c364401148012082630d925825f6b48c01080224290008c02c474008030810414c000016885300000114200b91f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x343861947e23, 0x34a88304dc34, 0x68ac6529ecc82c, 0x686f15b10c8417,
   0x67f1769a50b20d, 0xcdd346b271184408]

def area3 : Nat := 0x1b40000000000000000002001844184000041000001b4802000002900000000000c02400000020088230000802300e

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2366

namespace Seven.GateStar.Bank

theorem r034344223 : AllLabels ⟨0,3,4⟩ ⟨3,4,4⟩ ⟨2,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs344F.fits Hubs223F.fits Hubs034N.sound Hubs344F.sound Hubs223F.sound true 2 Joint.F2366.selected Joint.F2366.complete

end Seven.GateStar.Bank
