module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs251FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2899

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs000F.chart Hubs251F.chart
abbrev Covered := Masks.Cover ⟨392,1,33614⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3338ac05c4dc5cab8e24a, 0x19649230e3551e87a3c, 0x1aa489c4b23a8e00c02, 0x1a74720ee04aa34ea3e,
   0x3528e46d60642a9141804, 0x35586ba57874389ac9432, 0x1aa461c6aa50a00ea3e, 0x1a8465d6ce551d46006]

def area0 : Nat := 0x32c0c00654108061c18205bc000041000a061c048000000113cc1ef026c1aa160c08b05240820000082112414800001be

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x197bd9c6c3569c0943c, 0x3558e4595c8d321400a03, 0x34e71368ee71380f03806, 0x1a7c89c0ad4a9d4e64a,
   0x1a93f1c0a93b0f06405, 0x355a9471c4c0581c0c836, 0x3528ec1d94c4549dce238, 0x3408cbc99cc34da00ec11]

def area1 : Nat := 0x204290000489100440013ec401100c4000000022833c08804a810800a040b0010400902400000bc4010018000842c000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18cc1dc0aa4b0f85005, 0x1a0c7232d6581907011, 0x34e9d46e2af2702a9060e, 0x3558cc41d6e2311287c3c,
   0x35295491c0ce572ad0e50, 0x32a9146ddcaa3a9287c36, 0x1a947210e1571c04805, 0x1a03d9c6e254a387c04]

def area2 : Nat := 0x500120123c10a002840a14f400a026000100005211450104044802c040040800000021420000000010800005080000000

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x32a87ba59eb0541d47c38, 0x34195491d2cf581947238, 0x32c92441c6aa38124783a, 0x3368e3819cc85cab80e05,
   0x1a9c65c470328f03806, 0x1aa3e9b8bc3a8e81c03, 0x1aac6e0ee04aa24ea3e, 0x1a947150711f0a8440c]

def area3 : Nat := 0x11244621444100041c50015fc102010014400200000000401040052e100015810405421044401048000004200330000000

theorem checked3 : Covered area3 :=
  Masks.Cover.product (Masks.Product.column 392) hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1a941e02f6702b4e23e, 0x1a94620ee5702f0640c, 0x197bd9d2e35e1c09436, 0x1aad0236a851a347822,
   0x199be9d2d6592b91a3c, 0x195471c6bc3a9c48e02, 0x1a946dcca9541d47838, 0x1aabf1c6e257258e24a]

def area4 : Nat := 0x1000300040008028c00313e40a400000001000000010000213d802a10e047b123440b020402810e400000000000000073

theorem checked4 : Covered area4 :=
  Masks.Cover.product (Masks.Product.column 392) hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1aa46db495491d4803e, 0x1aabd9c6cf55224923e, 0x1aac71c0d4562a5003e, 0x355a0c21c4a44da34c23c,
   0x3489b49236e959228e23c, 0x32f923d994b9391c09440, 0x32a8cb99caae3c9c0c45d, 0x3558b3a55c96389909c4a]

def area5 : Nat := 0x80200080126400000000810000081000400113f80fc13f04d403d009f000c000021004f024000812904fe

theorem checked5 : Covered area5 :=
  Masks.Cover.product (Masks.Product.column 392) hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x3559646dc4c84ea34d64a, 0x32c83b8190b94aa28e03a]

def area6 : Nat := 0x206000000000000000000000000000040110000004004000400000100000000000000900000000

theorem checked6 : Covered area6 :=
  Masks.Cover.product (Masks.Product.column 392) hubs6 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2899

namespace Seven.GateStar.Bank

theorem r114000251 : AllLabels ⟨1,1,4⟩ ⟨0,0,0⟩ ⟨2,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs000F.fits Hubs251F.fits Hubs114N.sound Hubs000F.sound Hubs251F.sound false 2 Joint.F2899.selected Joint.F2899.complete

end Seven.GateStar.Bank
