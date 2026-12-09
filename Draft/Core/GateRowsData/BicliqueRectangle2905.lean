module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2905

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs033F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68f1563271165e, 0x693394f1dca62b, 0xd2e4cd561a14c452, 0xd2e149f419e0a635,
   0x60aca4f934922d, 0xd1e0ef862a9d3819, 0xcde450a63271168a, 0xcc614c7632ecfc53,
   0xc9a1cea50270f02b, 0xd0e1cd86a234d835, 0x692fd6da7cc65f, 0xcfa08cb5e9b86e35]

def area0 : Nat := 0x42450906243cb142c78b572c1ab0e2d10b000050b042040312805bb963c2cb36bf4c315a45214b2c94902024ef04b0000

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6732e8924d125e, 0xd264ad55899cc63f, 0xd1dfec65b9145620, 0xd2de8a5429b8a441,
   0x68537873397a8b, 0x61cea53a70c652, 0xce22ede5e98c6a31, 0xc1db2c24e194a451,
   0xd321cc662a712441, 0x68d2f6329cb01a, 0x672ff50a28662b, 0x69300631bca22b]

def area1 : Nat := 0x724c4b9124090a221e0216380400010280273dc4191100108a7ac0209c785ba16ba1b307a408a1500082a1ac00019c472c

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6710a6bb193c8d, 0xc49b6a751a350a35, 0xc51d8c5538cc5617, 0x1a34fa00dc5ba84c25b,
   0x671124ca14c24a, 0x6970e673107e2d, 0x66d146c270ce2b, 0x698fd6f2950c53,
   0x6972262a24dc17, 0x654fe6129ca02d, 0x61cda6aaf0662e, 0x66d126f29cc65e]

def area2 : Nat := 0x20820c940803684699b38800100004810424080228c00042080be4a6908e18c1000110c0300200440000000042b90a3

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x68522632950c6c, 0x684c65d9b0be41, 0x654fe6c2f4c652, 0x5fec45fa0c6a24,
   0x684c65d9b0be4c, 0xd1e00bd319504419, 0xce594a5379b8b617, 0xd114e6e2f0642208]

def area3 : Nat := 0x1180080907c448000849110200001054000000044800000a000c2018947410814f614e0500000100400094f41580000000

theorem checked3 : Covered area3 :=
  Masks.Cover.product (Masks.Product.column 392) hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2905

namespace Seven.GateStar.Bank

theorem r114033454 : AllLabels ⟨1,1,4⟩ ⟨0,3,3⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs033F.fits Hubs454F.fits Hubs114N.sound Hubs033F.sound Hubs454F.sound false 2 Joint.F2905.selected Joint.F2905.complete

end Seven.GateStar.Bank
