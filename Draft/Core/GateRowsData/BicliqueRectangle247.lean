module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs135FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F247

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs123F.chart Hubs135F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18da8cc224, 0x16b9406004, 0x17ebd1142e, 0x3548a35184a3,
   0x1a34d9b48a, 0x15aa8d1451, 0x151a6d1261, 0x19ac6626c3,
   0x18ab894465, 0x19b3f4600a, 0x16a168a228, 0x18ab71245d]

def area0 : Nat := 0xf7ecebb475d99bfe2b1ebb67e0cbde3a5af12e7dabd78dcabd6aa7ebde3501036bedb3f66402d7f4ec997e76fbf9fbdf9fa3eed80b26853976e45bb32e54abdeef1e74065c993264c9b83be7839e3d69bb62f5eba22a5e99f2c1dff70e788042ad1f962c789562c482d6271a3a72e58a1a0f78fc2085cdf70edf901b6edb3767fd93e7c00a36760ea970a5cb9602540960adc9122a6c9c3374cbd76c9db33ed58f1e2578d5e0b58bd78e1eb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19ab1d8230, 0x1a235c9a30, 0x16b188a028, 0x19b4546c06,
   0x1833f5a861, 0x1a34c9b86a, 0x189b28ca2e, 0x18aa8c5014,
   0x19ab5cde2e, 0x1511c8682e, 0x1a33ed8465, 0x1a32853661]

def area1 : Nat := 0xd0680cbd52f5db362e400342052b972c02a146bd22c78cd2ac76b582d60f50a96035ebf7e545ac52106af508dda900001857ad5a3d76fd7ab7ee1eb76ed1cb80034cad02a543d7ab5e9012244a012a50010240001025f1a3cd9e105df9f1f15bdffe35ff7841a6c51e7cfdf3f22e151a4e6bda94461d137605c82d4e9500d0e3d081cac4a95228d3b8868f08008000000a80227687ba9d3e503a74e000834a3f1a5dfbf3af4f4fbf5cbcc3f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x189b0c5018, 0x18ca80a028, 0x17ebb9ae30, 0x19d3f5142e,
   0x1a8454ca61, 0x1a544c6e28, 0x19aa34a02e, 0x178b5cd430,
   0x1a11c4de2c, 0x16e28cb224, 0x1a32288a17, 0x1a73513c22]

def area2 : Nat := 0x766878840415a8b668030a2ec049b2328d9502002abbb9c1352643807f654b935ec0cfa2095a857475fbf662c990042c98000b09b874c9ab341c06f77edd9a5e017905601c79a3668d950a0488522548014280000009f9e1f3d3d0463ee9a9e42d9f8f2efcea36c429bf66fe6bdfc51b013fff9d242fd98f3ed885f227d7d77ff9bb266190b2644abd36e5db763efcf9f3ffffbe7e74676ed1cf9f7efd7ab7d6881e3558972000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x19ac34ea51, 0x1a1228fa17, 0x16528cfc50]

def area3 : Nat := 0xe01000060a3801000102040c02add880a29000060c40a1c0060000206081800107041830018000001a19600500040010000033e2030e1030000003030c1800000180060000000000000e000000600380018310005030c101040618300100040a0808600000000c000000010080000000003121010608000020800000062018300000000000000000000000000000004403000c30404101860800000000000000000000000100100040a080

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F247

namespace Seven.GateStar.Bank

theorem r001123135 : AllLabels ⟨0,0,1⟩ ⟨1,2,3⟩ ⟨1,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs123F.fits Hubs135F.fits Hubs001N.sound Hubs123F.sound Hubs135F.sound true 1 Joint.F247.selected Joint.F247.complete

end Seven.GateStar.Bank
