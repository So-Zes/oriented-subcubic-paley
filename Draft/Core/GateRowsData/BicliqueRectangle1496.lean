module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs541FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1496

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs030F.chart Hubs541F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5dea53d9681207, 0x67f206f1583a14, 0x5f2ed479f0a409, 0x612f15a2148c09,
   0xd29eeef76b208421, 0x624ed4a2309612, 0x65117479588c21, 0x5f2ed4fa30f60a,
   0x64efe77b9c9612, 0x63ed83d9584209, 0xcede4d65ea7d0e14, 0x660d95a230b412]

def area0 : Nat := 0x2fdf962c71f3e6c79a361970f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x686ef3e158240e, 0x650d54fa10bc19, 0x61cef5c27d160a, 0x67f376f2f8ac14,
   0x697208b9ecbc21]

def area1 : Nat := 0x400000080840608103240c0

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1496

namespace Seven.GateStar.Bank

theorem r012030541 : AllLabels ⟨0,1,2⟩ ⟨0,3,0⟩ ⟨5,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs030F.fits Hubs541F.fits Hubs012N.sound Hubs030F.sound Hubs541F.sound false 2 Joint.F1496.selected Joint.F1496.complete

end Seven.GateStar.Bank
