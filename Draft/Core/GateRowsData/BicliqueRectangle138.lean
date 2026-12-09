module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs214FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F138

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs044F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x628a64ea287c30, 0x62ad2571844e15, 0xc6dc4d74a9bc4001, 0x69b3d6facce205,
   0x689197e250d059, 0xd3e28d74b180500d, 0xc45b8a2411e05e0b, 0x6891b621a07810,
   0x6691971a8d241b, 0x694e5713054c3e, 0xd35bedc6ba8cc81a, 0x68d0c80a8cce3c]

def area0 : Nat := 0x74dc0000001dbf0001f7ce92d24877bd2585dec84cf8b85bf97fc0000000ffc00005bd36fca420fb059a96f85bebffc7df

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6371564aa4e22c, 0xd3a28fd6b9806e0d, 0x6a9427cbd14434, 0xcd2008a2c1043c1b,
   0xd160ad563adc6e2e, 0x6190271b04ec71, 0xc4600c450960501b, 0xbf5a8bf441440801,
   0x6aae2511886808, 0x6510064aa9427a, 0x6ab368e1a07816, 0xd11e0cc4d1844c0f]

def area1 : Nat := 0x9d77b5f1343a5600020a275d7e5793db7729fff9ee37cfa4e00010040003aa900010d7439c0084801a792901004421a8ab

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc09c6c85ba346e17, 0x60abf5ba207806, 0x673168138cc218, 0x695487eb894637,
   0x6a4f5692a51427, 0x69b0d6facce205, 0x69545861d4783b, 0x68afa6fb0cea17,
   0x6ad1b6d254fc2c, 0x66d15762485816, 0x6950c63accce2d]

def area2 : Nat := 0x90140002022ced02004d182bc000b2b400600080008ac80004391cf64006abaab6d04073d3ffe4efd2bdc3d9215

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F138

namespace Seven.GateStar.Bank

theorem r001044214 : AllLabels ⟨0,0,1⟩ ⟨0,4,4⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs044F.fits Hubs214F.fits Hubs001N.sound Hubs044F.sound Hubs214F.sound true 1 Joint.F138.selected Joint.F138.complete

end Seven.GateStar.Bank
