module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs050FSound
public import Draft.Core.GateRowsData.Hubs124FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F151

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs050F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6831c642c92255, 0x682cf5521c801f, 0x67501783ad288e, 0x690f8572388e0e,
   0x6912b75a588e0a, 0x674ec6ea58f83c, 0x6a9246ea00800d, 0x632cf5ca00b813,
   0x6511675a90b047, 0x690f94ea38f047, 0x65ef04ea0caa0e, 0x667235a990801a]

def area0 : Nat := 0x37bf1eefdff07aff8ff2bd7ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66508642dd002d, 0x6a90873a74f21e]

def area1 : Nat := 0xd0000008c00000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F151

namespace Seven.GateStar.Bank

theorem r001050124 : AllLabels ⟨0,0,1⟩ ⟨0,5,0⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs050F.fits Hubs124F.fits Hubs001N.sound Hubs050F.sound Hubs124F.sound true 1 Joint.F151.selected Joint.F151.complete

end Seven.GateStar.Bank
