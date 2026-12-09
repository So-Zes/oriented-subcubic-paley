module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs115FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F129

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs044F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ab19711d40801, 0x638e5571c40a02, 0x2e3551d87605, 0x6a51b722b87a30,
   0x6a8ae388f80802, 0x6a919711d8923e, 0x354551c47a02, 0x638ce5520c5001,
   0x6a51e569d4e603, 0x632e5551c47801, 0x638ca551c47628, 0x630e0551cc6a28]

def area0 : Nat := 0x94ad59d021a49302684b902620ca06da0d212ec59c16ba59b90ad59d27ba49302685b902629ea06da0d212ec59c16ba493

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a51e568f07205, 0x6ab1c8c3987004, 0x5d8a8340f05801, 0x6a51e54a0ca604,
   0xcda38e52d9406c06, 0x6a4e570aa8ea3e, 0x6a11d571d8e603, 0xc4216e972afc7811,
   0x3528dab07a05, 0x636e3550f00401, 0x6a0e23b1c07c04, 0x6a91a5d2a8ec39]

def area1 : Nat := 0xc21d00214a557f194400032c8f7b519557910840007299007c21c000118400014e4400027c441519409914e00864619015

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x353549d47c01, 0x6a91c719d4763a, 0x632e5709d47400, 0x5c6aa3a0ec7400,
   0x6ab18733955606, 0x6a71c7338d5a06, 0x6a9196e1d47407, 0x68f1c632b8e615,
   0x6a51b731d47a03, 0x6a11b712a87605, 0x6ab1a72ab0ec72, 0x6ab1a6f9cc4404]

def area2 : Nat := 0x10c20088080190250035f863a0092da0000046310fb0ac0200000002210c190080477816d00030da441000005300008101

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6370c72afc7c01, 0x69ac1571d47602, 0x634e36fa80e204, 0xd35d2ad4f19c7606,
   0xc69caa02e0c82201, 0xd1a34ae3a8b44817, 0xb953a742a8e8381b]

def area3 : Nat := 0x40000000000000000000000000400000040086c04c00b6000010002981380080025051c008

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F129

namespace Seven.GateStar.Bank

theorem r001044115 : AllLabels ⟨0,0,1⟩ ⟨0,4,4⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs044F.fits Hubs115F.fits Hubs001N.sound Hubs044F.sound Hubs115F.sound true 2 Joint.F129.selected Joint.F129.complete

end Seven.GateStar.Bank
