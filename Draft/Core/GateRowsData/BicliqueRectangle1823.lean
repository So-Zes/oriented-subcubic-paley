module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs314FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1823

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs314F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6630479ac4fa24, 0x6a6fb74308a01e, 0x6a3035d1f4ba24, 0xca52490409303c0f,
   0xcf1e8f3742e95e0d, 0xd31f6d74d2403c11, 0xba93049241101e0b, 0xc8606ba481f4f41f,
   0xb8d62ac481f4bc0f, 0xd4662f37422c7c1e, 0xd39ccb7381203c0b, 0xc35a299480fc3c0b]

def area0 : Nat := 0x2201b8472d08b066012e00220fa47bc01006680080028000532c4c3524c49a100c483125c4090260002030865f54fc4db

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc6de67e3a1304a1f, 0xcf55e903d0f83c13, 0xbe5ce9548110440f, 0x532883f15c9013,
   0x6ab1a752bc900b, 0xd0206e84f2204e1e, 0xd55d47d1f8e85613, 0xc6594c9240fc560d,
   0xcd95e9139960580b, 0xd2da2ad49240a00f, 0xd322af6489201a01, 0x6792378298ae1e]

def area1 : Nat := 0x308c90f1400900140488026181110000c03100008014149aa0612161002200286b81048432002041800004100000212102

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x67b0279add4a73, 0xcf25b212c95c9013, 0xcadd0c33f1101e0b, 0xbd996a6250fc3c0b,
   0xc79e6c354a40901e, 0xcc64ae8532443c0b, 0xcfe4302729c09a13, 0xcb61aea579203e13,
   0x65326812408c13, 0x68ae74c24c900d, 0x698fb54244b01e, 0x5d4d3589301e0b]

def area2 : Nat := 0x1424158016032a9da84230180051908c12419248420020009030008814060a181f440800081a810068b713600000000089

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x68b215b9f4b00b, 0x656f86fa40ae1e, 0x65302489284a0f, 0x606ea4da44b217,
   0xd4246df6da8c7c1f, 0xd51d0cb341943e19, 0xd46630579adcb046, 0xd0246ea58abcdc3c,
   0xbd9c4903e980ae13, 0xca9e6df3895c900d, 0xc1178b1460e01a0b, 0xb7d9695481101e02]

def area3 : Nat := 0x2082500a011f800010891400000000049a0001309021800040111a232641041020100804c000041240a40041b00001106

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd51d0a63f120260b, 0xd3a68db4c83c1a0b, 0xbd9e0c34c1a08c0b, 0xcd13081301181e0b,
   0xcf63cff5ea243013]

def area4 : Nat := 0x1040421010040001a000000044400000400000042000004010000000000000000000000400000000010000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1823

namespace Seven.GateStar.Bank

theorem r013314121 : AllLabels ⟨0,1,3⟩ ⟨3,1,4⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs314F.fits Hubs121F.fits Hubs013N.sound Hubs314F.sound Hubs121F.sound true 2 Joint.F1823.selected Joint.F1823.complete

end Seven.GateStar.Bank
