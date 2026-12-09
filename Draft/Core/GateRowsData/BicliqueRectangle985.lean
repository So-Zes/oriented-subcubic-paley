module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs141FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F985

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs120F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2e46ba1cb80e, 0x31d723258064, 0x18b2ac802a, 0x34f8eb918039,
   0x1ab2750023, 0x3538f3e5ca02, 0x35675aace44e, 0x3338421cb839,
   0x3568eb00d60f, 0x31d6b238e432, 0x316843756423, 0x2b2559c8b815]

def area0 : Nat := 0x3e6868e065c09c367c71b166c89b3e7cf9f2474d9f1c7c68b3e6cf8f366418f363cf872e6c19b1a7c79b0638d1a3c68d12060018206081183224409320401a1448010343458d1e3c0802c6858e3e7c00c347c71b1e6cdb797b57dfb6ac5cb1eaffbb327f5cf576e5835e6d3ef77bdd9f96bf79fdecdd9bcebedea36eedafdffd7a3172a1abd78d18f1215589546dfbb5abdfaf226cc011464d82572d7e3868878f973e34794004890024c99

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x35687aac9c20, 0x31573300e40f, 0x2e43a1c87a2a, 0x31e722bd145c,
   0x353729c8da55, 0x353759909c14, 0x3538b1c80400, 0x33589398742a,
   0x31888ab10e61, 0x31e7234cf23b, 0x35699b910e2a, 0x2d5321387627]

def area1 : Nat := 0x56a508f56281a950a53ab528d7ab57ad58b121152fdf8e1e04e052cd570d54412b77e3d20378947255a3422d40992025ab10244c89224004009c2234e0050913244cb14950274c8d181162c0215200000000400100015aa1a395825eac78d0ebc129023c786022168f543c72a00b412f1a3d38258a178d1cbc729423c68f560148b142468714a40ad1a204885a09500048802054bc6af56097a8402002900a008f1a3d5aa4a2c18e0e3c703

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3396ea00c600, 0x31d600c82002, 0x30f601acaa47, 0x34f6b3011c79,
   0x34f87bc9d64e, 0x33a82b913a39, 0x34f87aace439, 0x33872b0cc801,
   0x19d4593a2a, 0x34f8eb595610, 0x2d567a74e45c, 0x356a8c69ba39]

def area2 : Nat := 0xb7ee1c7e35c0d1b66e313aa0eafb964e9dd1752dc78f46a81bfecbc76374095365ebd3aa04a9bb74e8df0650d85244480300e8583044449fb754191ba0028008181850214d5f2d4ea8281ea9c3e7651d1a70e2d1aa05da03a206fbd1e008511b4ce9368968e132f42840f46a9d3e20205a270f9d1411979587de800016805a6748000044805080d82222848b70010090084028200fbe2034e079021446d33a4122122008a51e103d11b7cfd

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x32672374e45c, 0x31e6426c5802, 0x34f398c81004, 0x2c0321609c21,
   0x3538f321565d, 0x34f793954632]

def area3 : Nat := 0x20483002810412243a10210000009d3810e104890a9c02302a4681022400012357271a9c0a11c113804e1c000001c08502002a44e013855030227009c2a01000008001048f1c147840c0000408000041224180040801100000112240801020001002440910040011000088020000800244011020000102000010004080004408000000000000011024401000440000000000000009100448800000000000000000000000000800220081022

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F985

namespace Seven.GateStar.Bank

theorem r004120141 : AllLabels ⟨0,0,4⟩ ⟨1,2,0⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs120F.fits Hubs141F.fits Hubs004N.sound Hubs120F.sound Hubs141F.sound true 1 Joint.F985.selected Joint.F985.complete

end Seven.GateStar.Bank
