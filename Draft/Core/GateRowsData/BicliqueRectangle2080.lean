module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2080

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs000F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66b15882786c03, 0x68d1b79284f424, 0x684fa6d2791417, 0x5f8d75c9bcba18,
   0x61ad4619e47828, 0xd3226e562308ca1c, 0x684fd7a2b8aa17, 0x6a52c89b691230,
   0x5f8da61224ba3b, 0x632eb509bca017, 0x68cfd7a1645c17, 0x638cc611882e0e]

def area0 : Nat := 0x25ab5b3f5a9f7ff5ee89a9dff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x620a13a9406024, 0x684e3611bc5017, 0x5f8a33c9d46c2e, 0x6851072b69125d,
   0x6ab136d30cca45]

def area1 : Nat := 0xc62a06a0000045fe24800

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2080

namespace Seven.GateStar.Bank

theorem r015000514 : AllLabels ⟨0,1,5⟩ ⟨0,0,0⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs000F.fits Hubs514F.fits Hubs015N.sound Hubs000F.sound Hubs514F.sound false 2 Joint.F2080.selected Joint.F2080.complete

end Seven.GateStar.Bank
