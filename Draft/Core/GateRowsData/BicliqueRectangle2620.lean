module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs413FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2620

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs413F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2d65ca18f22f, 0x1a44117279, 0x2fd5d278c861, 0x1a0b3d0040,
   0x3166e0c86017, 0x3333c97c8e28, 0x3367b33d80be, 0x34fa5c552a40,
   0x1a33358032, 0x186a8ca228, 0x187a00800b, 0x199c91d064]

def area0 : Nat := 0x590400088000008004000000200008000012208802590424000800000002da68ef220800026bc88208068262422442012000800000003fbe001351c3e70424c073a9e926273e06501205ff7b97ff7ffbfe117fdfff775e7eb7fedff77efffff5cff706700006b280006100000c4310c2e32b00c651064016500005ff7fbfff5ffb7eef7edbdd377ffeb7fe5ff67eef7ff7cfff5ff7efbefafce1eff2e9bffb77ffebbfe3df7f7ed3dff7ffb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a0bc90055, 0x2eb61a74802f, 0x1843217248, 0x31686b3d1c1b,
   0x1a7b3c801e, 0x167b01000f, 0x3414718ca232, 0x3107db593618,
   0x33358190c628, 0x3368a9446428, 0x34684371908e, 0x2c33c9444810]

def area1 : Nat := 0x714800000009a2d948002afcb4c2000abf2534a29277c80a000024229dabf690002925929ac274cb6c21928ec239db8b480800000000000016c067000001b0104000059400000800320fc2fdee9da83485ee56f4929b5bbdc651097b7ece6ddbdbecfc2ec229da8bea5ee4672b29b5bbdc6dbab7b6ec22ddbcbe871499cc0d23febd94b9a7afcbce74cbeff3d3deaf77ff9becf6affef0002dcf3d25b29fe1e749f296dcf76bff6fb42ffef

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a7bf4c843, 0x19233cf255, 0x33a5ca40f221, 0x30d471441408,
   0x19d3c8f228, 0x34ea41e48022, 0x2dd6128c6430, 0x33a87a6d0010,
   0x3243597caa1b, 0x3417936c9c26, 0x3366db5d3630, 0x333451e4b047]

def area2 : Nat := 0x8029232480ba6e69c2c000021236cc29a7fb84c23700cbe60e509207ed5a25a48000000025216cd69253082d254e54bb4bed9f755f55005a4880003f53771c85f965300af775f54bb4bacbf632483a21a48b4830003fe3acc9b21208bee32402bb100031831642bcee61d0824003513fb67987504dc83f44c9cebacbff77dc5a21a4890823f53771fccf961208bff6dd44bb48e57c037e57fdfe61f6c3fe56f33eb77fb7fb47fa7fe5cbff

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3418b3c9d00a, 0x2d44ea44c255, 0x34e87bf5e480, 0x34c84320f20c,
   0x3256a2e4d408]

def area3 : Nat := 0x8000000002505d21430800000000c2258508003002440200084420800000000000208da6400802631090804208084020000000000003005000148500041007216001101000110001040800000000000000002080000000002000008000000040200084420800038400000000da67048824394900042080842b80084420800038400000208da67048826394908042080842b8000000000003505d21578500041007e1658510103013400104

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2620

namespace Seven.GateStar.Bank

theorem r035413444 : AllLabels ⟨0,3,5⟩ ⟨4,1,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs413F.fits Hubs444F.fits Hubs035N.sound Hubs413F.sound Hubs444F.sound false 2 Joint.F2620.selected Joint.F2620.complete

end Seven.GateStar.Bank
