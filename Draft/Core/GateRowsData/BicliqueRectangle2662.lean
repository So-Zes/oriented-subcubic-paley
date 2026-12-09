module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs414FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2662

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs443F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19d3c8f255, 0x2d65ca390e08, 0x341921e48020, 0x18b3c8f255,
   0x33a99b75725c, 0x31566264f218, 0x1a44219e79, 0x2f05c9004220,
   0x2f8679e4d04e, 0x3256e2c48e28, 0x324792e50008, 0x199c217232]

def area0 : Nat := 0x3ffc4b000000000658eb300001b03fd00003ef0eb11fbc7f533d04b000000000000cb00000000239000032c0cb010004b40d949490000b6b00000002ffc119290c9b72490ad70e7cb697ffccfe46551cf375fefe2109dfeefd9f7bffffefe7ffdfff4d949490000b6b000325e2ffc119e94cbf7edb7adf4e7cb69bffcdfb30b3bfbb7ffcfbfffeffbffff9ffffffefffffefff9ff4ddd4655bef1354693afff7df3f5ddffaeb2edfdfffffd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34167ae4aa10, 0x33387bacf232, 0x34d5c990801b, 0x34d502388e0a,
   0x2f24c1002e10, 0x341401601408, 0x324759e49c47, 0x34f9233d9080,
   0x3367c208aa28, 0x324679e02810, 0x329401545c20, 0x2f24c1043609]

def area1 : Nat := 0x40118b2aace0b260180000001a92aae828a4af10a48ae48b3423a8bbbefa18ba21d08f0002f9ebca6b8fea7b9ed96fa8ab0cb06511946e9e0000000acf67dbbadef1c2cb29310e70e490cb09d62f62a9e0000000acf63dfaefeb9f2cb29b50e72bcf44351000000000643c0000001900000000064b500400011094011882befa10b60180000003f96bca638f483118c96f8882463ffff9fee6bae63d6ef1985fff9eeaf3beffff6d8da7fff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x33389ae44013, 0x34175b749c10, 0x32467afc6426, 0x2b9471e0580b,
   0x2fb661e44c1d, 0x2dc632652040, 0x3335ba38dc50, 0x3247a3288e1e,
   0x2fb679e44808, 0x3317c2891c30, 0x329481b8aa0b, 0x34190ba05a1e]

def area2 : Nat := 0x21ba000208a8628120000218a000218a06e2120000209a203ebbb611a48ba6a81200003bfe308ef8b26fbd25601aebb8000000000200200022120000000800800088000008008000c94ebfb12db2dbdefa332520effed2df3dbcee3124920f3df00021fa000248b862800040061ca50075db06e3004000209aa00cabb611ac230002a33120dad4b98c60ba841004f21eabba038040000282320a29234004860e98d851a4b9d25a00ac2b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x308791448e09, 0x34a7c33c902f, 0x32563a98fe79, 0x33e823ad1430,
   0x3235ca38c808, 0x32b6b200aa34, 0x2d450244801f, 0x33c5ca40340f,
   0x32980238aa0a, 0x2d64c238aa1e, 0x344923ad9408, 0x2fb50228801f]

def area3 : Nat := 0x5b5c00039410c44218619000000021310845a7c691390565100000003944bfa08008960000a532fb89f22b700082138dc900000000000dfa000089610888423698df237900001088de819450c6b948ffb0000e9f0001cc2a7b89fa3bf4697bb4cfd90000000000000000000000000000000000000000000000000473810418452c44a1810c00006110c310845ef818c0039541000000021004220800000108821135884321cb000831b8420

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x2cf64260f24e]

def area4 : Nat := 0x20000000000000000000020028008000000200000020000002000000000000000000002002800800000020000002000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2662

namespace Seven.GateStar.Bank

theorem r035443414 : AllLabels ⟨0,3,5⟩ ⟨4,4,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs443F.fits Hubs414F.fits Hubs035N.sound Hubs443F.sound Hubs414F.sound false 2 Joint.F2662.selected Joint.F2662.complete

end Seven.GateStar.Bank
