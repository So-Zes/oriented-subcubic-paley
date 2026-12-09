module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs431FSound
public import Draft.Core.GateRowsData.Hubs455FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2433

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs431F.chart Hubs455F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd3a8cd4651a85c18, 0xd19868a351648218, 0xcda2cc6351845219, 0xd1a1cfe622910a30,
   0xd39fadc6a208f430, 0xd326d1586b093631, 0xbf5b8a3309445008, 0xd3a1ad6619b8a633]

def area0 : Nat := 0xe00701400710900004010000180002210100206095c241080e00701460710122004030006582420f101320c401190c183

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd39a8c44d9844010, 0x1a74c2410b63a8d3651, 0x19b455dede4aa28d461, 0x188a8cd466308a03207,
   0x1a34da1b095fae0d437, 0xd3a8d166a26c6a30, 0xd2e2adc6a290c461, 0xc35e8cc51984a228]

def area1 : Nat := 0x40040009204000f62400014265010201109500400040041084824208002000084240009808000802a10940024824004208

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcda1cf4351446228, 0xd19fed4311186019, 0xd194c6b33984ac18, 0xd2214fa6426d1410,
   0x18abb1a6c34319c5a17, 0x17ea94c45d2c890300c, 0x17eb714e8d448cc5009, 0xcda1afd4e98ca228]

def area2 : Nat := 0x12000821d00000000210100000004c04000020200319006c01100000100008a00001080000000020800a00000085420c48

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd19a8b8459a8c21a, 0xd1a20d462269142b, 0x1a5cde1cc435184a852, 0x18ab519cc5459b8b618,
   0x1a24a200dc6a2286012, 0x1a34ede2c7519a45018, 0x1a64aa2ad84da29085b, 0x1a5c55b0ce5199c602d]

def area3 : Nat := 0x2080002902000200200000080002802000a00200002080800982000260000000808e026008a00c8000023000a00882

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1a3bf5a8c35a1ecc829, 0x1a743588a34f9446c30, 0x1a34ddbc9f329589430, 0x19b43d90c3509a86a23,
   0xc3daac3311445018, 0xd3a1ad5619b8cc4e, 0xd19fadc6a2286020, 0xcda2aca451a8bc16]

def area4 : Nat := 0x9800002089000100082031000000300000888270080000000980100800000061090821100702c8030004801

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xc55b8d44da2c6c2c, 0xd3222a335188c219, 0xc35fcd85e98ca228, 0xcda1ac14210c6207,
   0xcea2acf629acb218, 0xd0e00d43d1446c30, 0xd3e2ad44d9e8b628, 0x1873d1466a309445008]

def area5 : Nat := 0xc200000000c01000000000000001004e0100000010800a0814200002208000000000000000801c0000004002801000208

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1a3bf5d2d961b08c432, 0x1a3c358cc3529a85812, 0x1a74558ca4378c03412, 0x199c5da8be451eca249,
   0x19ccd9fab84198c6a30, 0x1a74558c9d28114601a, 0x197c5610dc6b30d1464, 0x19bbf5bcb3318cc6009]

def area6 : Nat := 0x820000600a903d204c02800a001340240302000000000000000000000000000420190802000800000000000000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x19745d8ca3331785012, 0x1a34158a9f458d43a18, 0x1a74c62aa4438cc581a, 0x1a7449acc3321385c18,
   0x18bb759ca3491446c28, 0x1a3415b89f45190c235]

def area7 : Nat := 0x800000080000000000800a1004000180100448308000010000000000000000000000000000000000000000000000000

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7)))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2433

namespace Seven.GateStar.Bank

theorem r034431455 : AllLabels ⟨0,3,4⟩ ⟨4,3,1⟩ ⟨4,5,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs431F.fits Hubs455F.fits Hubs034N.sound Hubs431F.sound Hubs455F.sound true 2 Joint.F2433.selected Joint.F2433.complete

end Seven.GateStar.Bank
