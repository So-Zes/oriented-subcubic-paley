module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs131FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F994

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs131F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6731a731800801, 0x31a732b4e83b, 0x3538f398e805, 0x319569d87603,
   0x31e70aa8e404, 0x6a8e66f9cc7404, 0x3518d395583e, 0x636a9441d8be04,
   0x61ce6398f47817, 0x35170ab87604, 0x351712b0e63b, 0x634e6712a0e63d]

def area0 : Nat := 0xf43f5093eae76f4eaeb8b9695fabbe8c7b5463f18db22ff4bf43d5093eef76f4eaeb9b9694fabbe8c7b5443718db22ff4b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd4226c73a0f45807, 0x6a71e8da887416, 0x6a328893515885, 0x6a31a6b2b51053,
   0x6a4e56fab90c01, 0x6a2db641d8d63b, 0x3548f3947605, 0x63cad398e80803,
   0x31e569d87401, 0x6970d72af81402, 0x6a732893551402]

def area1 : Nat := 0xee65ea338e629a1802523d72ca0018a229a5085dc6bf67681ffe5e8a3ca659a1c02503d22ca00082229ade49c86fee63a8

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F994

namespace Seven.GateStar.Bank

theorem r004131112 : AllLabels ⟨0,0,4⟩ ⟨1,3,1⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs131F.fits Hubs112F.fits Hubs004N.sound Hubs131F.sound Hubs112F.sound true 2 Joint.F994.selected Joint.F994.complete

end Seven.GateStar.Bank
