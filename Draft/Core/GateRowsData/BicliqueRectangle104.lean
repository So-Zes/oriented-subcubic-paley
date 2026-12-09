module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F104

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs041F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69108792588e16, 0x683016fa910e2e, 0x674eb4b2386807, 0x6831681304c840,
   0x6670c792e50632, 0x62cc8491ac4616, 0xc59ac96359247232, 0x666fa75a90f227,
   0xcb1f4e46fb004010, 0xc05b4c8509909c2a, 0x666c8532490e60, 0xcea02e4428b04207]

def area0 : Nat := 0xb604788520e1a20422485822b52f523fdab363ff8b562eda3000080ab22f10954040800002c0b322ed09920c48b3c24983

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6670175aac9c2c, 0xcb22d016fb214887, 0xd2210f4791ac6811, 0xce6190271b04f250,
   0x65916759a08e0e, 0x691206ea98b208, 0x67f027a2910e20, 0x66acf441806e01,
   0x6590175ac8ee2c, 0x68ad76421cc010, 0x690cf5fab4c024, 0x6910863224b616]

def area1 : Nat := 0x4a320030002401d20c100d007485cc3f58df00e403463808fb20cd0104111064420002f4ba1074c1bd2fd22eb267438883

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xce9e49a471a0b23a, 0xd2275014b220c85c, 0xd362cdf1c8d82002, 0xcea02dd6021ca010,
   0x691015ca20b817, 0x66b0f642ed005c, 0x62ceb521acd015, 0x66b02612acf420,
   0x6ad426ba489227, 0x5bec74f200c004, 0x6910f61290ca24, 0x62c92321605416]

def area2 : Nat := 0x608000802a108020008a000318aca291840000002c62a08a002280200016917a4f5194207f17d6663cb7204241541029b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x626cf521306424, 0xd21f4dd52274c032, 0xc21bec75ba201002, 0xc21e4cc55a68d063,
   0xd21e4cc4d1643816, 0xd3e2cdd521bcb820]

def area3 : Nat := 0x1000c1000000000000420384000000000000000c0000016c3185104000000000000203085d04580026c00000610595

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F104

namespace Seven.GateStar.Bank

theorem r001041421 : AllLabels ⟨0,0,1⟩ ⟨0,4,1⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs041F.fits Hubs421F.fits Hubs001N.sound Hubs041F.sound Hubs421F.sound true 2 Joint.F104.selected Joint.F104.complete

end Seven.GateStar.Bank
