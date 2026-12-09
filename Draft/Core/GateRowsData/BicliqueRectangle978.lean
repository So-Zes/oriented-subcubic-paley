module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs241FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F978

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs110F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd3e1ec84a1ac1401, 0xc49c8dd669687615, 0xce22ce9460b41e01, 0x1a7b911c7f218ec2008,
   0x67d2a87a38c614, 0x64af675b198021, 0x60af149a0c9402, 0xce25d1a67230c43d,
   0x6650674b750e5c, 0xd3e3d0d641906410, 0xcca3cc860208f23a, 0x6651a78acd0e62]

def area0 : Nat := 0xda59ad66e69d540c61fdf2f798860820210df6c8823e59104c43101160125b69aa97770a080060000000df7c2404a1a49c

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd4e1ee15a990aa41, 0x670f96e2752423, 0xce25120753917673, 0xcba50d43f9444600,
   0x674f970a748623, 0x65d18832d4ee3a, 0x67f0f668c82808, 0x665186aacc8c39,
   0x675056aacd181a, 0x674dd4a248761a, 0xd461cf36aad4d608, 0xd0244d64a1908239]

def area1 : Nat := 0x8ca88024086412808180000800000000000a080000f0a6bba4504001c361c410a063982de000002400001800840bac5541

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x64cdc3714c862a, 0x674f96aa74fe23, 0x69ec858190aa0a, 0x64ce14e9b8862a,
   0x69f0e6aad4d632, 0xd45eadd4e1f08a31, 0xd461cdf5c1384008, 0xb358076238f44002,
   0x6a3055a9f0b831, 0x5ead53f9b8c223, 0x69f40929906a0a, 0x674f172a510e1a]

def area2 : Nat := 0x4000002000dcd008207402b4800a7b00001650001000044000000123d22e2a28a09100000108182200220800003d21c32

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x65d0654230e453, 0x69f0f642c0c80a, 0x6acf94ea1c8c29, 0xc3d90c3569906420,
   0xd2e550f662d4e414, 0xc95ccb81a8c84c0a, 0xcfd7664318f43614, 0xcfa40c8631cc5e21,
   0xce1ce8c3b0f4581f, 0xc49cee5399184e0d, 0xb99388c230ec2c13, 0xcba0ae6599187029]

def area3 : Nat := 0x958b8020800e629088044d212422000200000004005500000120428400000000800000d1b4000000108400000000002200

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xcca0ce15aa24ba39]

def area4 : Nat := 0x10000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,1,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,1,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F978

namespace Seven.GateStar.Bank

theorem r004110241 : AllLabels ⟨0,0,4⟩ ⟨1,1,0⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs110F.fits Hubs241F.fits Hubs004N.sound Hubs110F.sound Hubs241F.sound true 0 Joint.F978.selected Joint.F978.complete

end Seven.GateStar.Bank
