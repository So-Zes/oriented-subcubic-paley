module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2363

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs344F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6750167a008e40, 0x69101641e43807, 0x69afa791e4aa08, 0xc21d6b2471244e25,
   0x5e4963c9689c08, 0x6911667a390e47, 0x674eb52200b847, 0xcce10f467ac91c5e,
   0x602f24b1386407, 0x602eb6ea751c40, 0x6910567990801a, 0x616f24b1e4aa10]

def area0 : Nat := 0x12cc5ba826c00012d51e7d7fc5ae86e01cf57ac5bf17dc5a11484549d27625e92af0c300025899a6c082d32e28e9ef857f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x676fa6b30cf20e, 0x602c859a00802d, 0x62f016b1e4501c, 0x65901529fcf255,
   0x69123521905007, 0xc05deeb4ea008024, 0x30f79258d655, 0x65ccf522006429,
   0x5e4a44f9383007, 0x658c03f1e4b207, 0x686fa793354879, 0x610ca4011c4e10]

def area1 : Nat := 0x414200900030df0000000800a009d36c430000000003430c902785de927c10507ac5789ca25fb16f651d836c4bf00001ff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd2202c85b8c03807, 0xd399e8e4011c401f, 0xd0e4ad6669e4aa42, 0x6670874ac85c10,
   0x690fe79258aa43, 0x5f4d6619e4bc0e, 0x620a4321283807, 0x62e96359a0b00e,
   0x667086eb511c32, 0xcf644eb401003216, 0xc259eb4438c84e24, 0xbad8680239002610]

def area2 : Nat := 0x11085b4802f479014000012c01300000468118818104a013804606b700001680208392008001004b8138124c69b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd3a02c7522006e24, 0xd221acf5219c6e17, 0xcea0ccf471246c2c, 0xc05b2a4270882207,
   0xd2256cf472284018]

def area3 : Nat := 0x52000005208280420000000000000001080000000042094f0000000000000000000000004000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2363

namespace Seven.GateStar.Bank

theorem r034344151 : AllLabels ⟨0,3,4⟩ ⟨3,4,4⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs344F.fits Hubs151F.fits Hubs034N.sound Hubs344F.sound Hubs151F.sound true 2 Joint.F2363.selected Joint.F2363.complete

end Seven.GateStar.Bank
