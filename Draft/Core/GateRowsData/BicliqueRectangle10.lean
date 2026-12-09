module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F10

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5ece2672a91445, 0x62cff632147022, 0x638f66a9e47c29, 0xcd9fef6759e42801,
   0x600c6429145e2a, 0x61cd5602fcce22, 0x600d94a20cf061, 0x67ea3469b87c28,
   0x61ce9651a86005, 0x6a52a719b8aa2d, 0x5e4a94a9d4a61a, 0x5fec6391184417]

def area0 : Nat := 0x14c40a2446c1ca00004c3172418b142448b1044d69000000007b44b900ac1cb1028082030408306344ae02444b107b0420

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6992a559b8b42d, 0x65f07581cc6a2f, 0x654fd6ca9d0638, 0x68caa429847811,
   0x5cea23c9406a0c, 0x66715511dc602a, 0xd198caa4ca142200, 0xcfe28b9468f02608,
   0xc519c964a944601a, 0x6968d329443006, 0x65115572147e11, 0x68d3f6aa0cd461]

def area1 : Nat := 0x81529124200956b4000441c4280240000020000044b4528834a132064800001c01210fa40000658000000012b4006002

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x5fe95429145e02, 0x68cbf37168220d, 0x69afd6a9f04413, 0x5ecd75fa289422,
   0x65f1b692590661, 0x632ee632c8280c, 0x610e95a9f07802, 0x648e45c1c49406,
   0xc55e4a74a91c4202, 0xb494677308d41807, 0xc59e4b8371140401, 0x5b2a74e9c06a0c]

def area2 : Nat := 0xb30008000048e0018b610b000000b1c76825a800003100001580328100469810044900000609000000014800001000328

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5a8be250d85003, 0x680e9561b86e11, 0x640fd6a3391453, 0x636a3469281803,
   0x59cbc4099ca210, 0x61ce9469141802, 0x65f1b83b656023, 0x6751675a38640e,
   0x638a74aa310647, 0x6912f8dac0b605, 0x6a4ff5720ca84e, 0x664e35f9549428]

def area3 : Nat := 0x21080020054000000886210880040000000010000210880120100120014810806120ce130c122000210302580900040001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x65f0875ac08e2f, 0x638c74aa0ce261, 0xd1e549b471541404, 0xd221cd55e2d5223c,
   0xc59e4e2551141801, 0xb8d88a32c1181806, 0xd1210f2549a4a815, 0xd35006a33970220c]

def area4 : Nat := 0x240090000000000001090300000100400002400b000004a10010000000000008000010004000100400000a00000008086

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F10

namespace Seven.GateStar.Bank

theorem r001014154 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs154F.fits Hubs001N.sound Hubs014F.sound Hubs154F.sound true 2 Joint.F10.selected Joint.F10.complete

end Seven.GateStar.Bank
