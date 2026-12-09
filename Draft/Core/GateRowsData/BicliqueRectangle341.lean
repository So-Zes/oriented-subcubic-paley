module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F341

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd526cc93485c2a07, 0x699106bb205c02, 0x684ca449acba3d, 0x6a5154e9a05424,
   0x636aa509bcba16, 0x68b0f6a1c47c24, 0x6691b642b91450, 0xd08e868238d8480e,
   0x6a6e552278e429, 0x6a313641a8ce61, 0x5f8e46baa44c02, 0x6ab1b6ba68c861]

def area0 : Nat := 0x4004510008ff34da447b1f80401080adebdde008e9fad16021818006900000209429072c0000000000d2c410427b8000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd4a22ca6426ca02e, 0x691358f390761a, 0x620c2280c84804, 0x6a4d7541a06024,
   0x68d1e6b9e8b817, 0x697457eb958e2e, 0x68f346e1d0d25d, 0xd2e16c8399bc6c01,
   0x62701569d8722d, 0x622e26b9947817, 0x638e56a9a82e02, 0x630a9378d05c18]

def area1 : Nat := 0x6484000c074a440401a5864a300d0000a69402500025a50010ea0094821c3b2020a2980ff6003000029aac283fc88ac000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a6dd519bcb224, 0x634ca5f2287602, 0x6851955aa8de36, 0x62cdc3b1744804,
   0x600e16ba145803, 0x68ce64e9a42e16, 0x690cc64a24b617, 0xd467513350d85a01,
   0xd568d0c63a793a96, 0x594a14e940742e, 0x6a74b7eb95aeae, 0x6a31a6ba791037]

def area2 : Nat := 0x4250000112100051624af400051c40000085004120c25022c88416019845000dc632000000200000041800004279ef7

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x66b1b89ab94867, 0x674fc6d2289202, 0x696dc561d86c04, 0x66d163b1849a24,
   0x6ad547e35d5465, 0x6a91d8cb294250, 0x668e4572891450, 0x690ff690d85c01,
   0x68ac8531bc4803, 0x602d4329847824, 0xd4dae76288e42e02, 0xc79ca72351405c04]

def area3 : Nat := 0x16700028006c33800400000000000004000924101000009ae1004000000204a9474104500000000800000050000108a12f

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xb91a8ad378ec4801, 0xbf5c4a8399645c10, 0xd323ca6321405c20]

def area4 : Nat := 0x8200000000000000000000000000000080120000040000000008000000000040000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F341

namespace Seven.GateStar.Bank

theorem r001140145 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs145F.fits Hubs001N.sound Hubs140F.sound Hubs145F.sound true 0 Joint.F341.selected Joint.F341.complete

end Seven.GateStar.Bank
