module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs052FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F397

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs052F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2fa7a1404008, 0x296379642008, 0x32c6b9e84010, 0x33455a490459,
   0x66649220884008, 0x353a0aed5810, 0x2922c8ec0e01, 0x33e5da490040,
   0x2ec3d1d81c02, 0x35688bb1987a, 0x302391649220, 0x64b103d1005002]

def area0 : Nat := 0xdd9f7bffe7ffdfb6dfdd7ddbed2fe73ed6377dd659ccb43bed7f77bbc66fdcf96b7dcbf7ae5bbc73edeb57e5ffbc4b41a6

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2fa491401004, 0x308491244608, 0x666e1621242e10, 0x5e8e26328d2650,
   0x33592c697220, 0x2fc762c88e10, 0x32d7ebb0e61e, 0x5f899248a0400a,
   0x32e5c2992420, 0x32567a8d1449, 0x32c792eca008, 0x3057a2cd3a55]

def area1 : Nat := 0xd3feaba0a7765b92db44bdaea09b5156a9ad3be29a128145177f86b31b64cca1219cd351244b21344086510c65917f0cda

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x30366329047a, 0x34679aa0ae10, 0x656a1490602808, 0x6590d6a2cc1005,
   0x652d45faa4de59]

def area2 : Nat := 0x6530118401610cc034853653e00904218460040108611e01c80880008022001801804080040000000000000100180f8005

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F397

namespace Seven.GateStar.Bank

theorem r001143052 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨0,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs143F.fits Hubs052F.fits Hubs001N.sound Hubs143F.sound Hubs052F.sound true 1 Joint.F397.selected Joint.F397.complete

end Seven.GateStar.Bank
