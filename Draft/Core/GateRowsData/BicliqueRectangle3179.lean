module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs115FSound
public import Draft.Core.GateRowsData.Hubs144NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3179

def table : Masks.Tables := Masks.Tables.stored Hubs144N.chart Hubs000F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a51c712b55873, 0x355702b07802, 0x6ad1956aa4ea38, 0x6ab1a61a0ce004,
   0x6a91071af1503d, 0x63518712b8e63c, 0x6a51c559d40a02, 0x6a115712b92a73,
   0x6ab2a8c399363c, 0x6a51d548f80c01, 0x2e3551d87605, 0x6ab1c708f80c03]

def area0 : Nat := 0x6524d59bffc5b7b9ee5ff4026fffb7ff5bffffdded992cbcf445914f318c6751d7f19d97fc7de1ffa7ff5f7f1ff37fffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a0e94a9d0e43d, 0x63519722a8e23e, 0x6a8fd733515036, 0x6ab1a571cc7c3d,
   0x632e3550f04001, 0x5c6a93b0e80801, 0x6a91e8e381563e, 0x630e1641d4a204,
   0x6a4fd709d09c3d, 0x3548e399523a, 0x350571c47a06, 0x35070aa4ea3e]

def area1 : Nat := 0x932ccc334ae00b0fc800004afffb75aeb39bee9c47b6ac44912e8cd726121965b6c0005bfddc7c6dd7ff43795f6dbf96d7

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3508caa8e83b, 0x3548c3855476, 0x350712b8e83d, 0x66d1b7b2a0e23d,
   0x6ab1c712cd5a70, 0x6a31a8cb993c73, 0x6ace5549d07418]

def area2 : Nat := 0x200800000000001284002979402084264c50000000a0ec104a0fc09a000156ed3fb1ffe73b0feb2eb5fef3fe8b3

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,4,4⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨1,4,4⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3179

namespace Seven.GateStar.Bank

theorem r144000115 : AllLabels ⟨1,4,4⟩ ⟨0,0,0⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs144N.fits Hubs000F.fits Hubs115F.fits Hubs144N.sound Hubs000F.sound Hubs115F.sound false 2 Joint.F3179.selected Joint.F3179.complete

end Seven.GateStar.Bank
