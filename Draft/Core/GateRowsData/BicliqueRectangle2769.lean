module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs241FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2769

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs000F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68d0d5e2349408, 0x680f44aa288a18, 0x5eace619dca222, 0x60eee581aca801,
   0x69d156a30ce849, 0x60aee5d9d0a208, 0x66cce5e1e8a208, 0x66d0d7630cd43a,
   0x66d0d761dca208, 0xba5c0cc541c8b820, 0xd4e0f0572acd1401, 0x66d25662c0ee06]

def area0 : Nat := 0x79a7b2a55bd42cd8d162ceab

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5ecce5e1e8c228, 0x69d0d70a6d2451, 0x62aee619a89210, 0x69cd44da48a820,
   0x6a705622cd0e0c, 0xc35d2a4419847208, 0xcd9caa8492347408]

def area1 : Nat := 0x51dd9f380d200027008c120

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2769

namespace Seven.GateStar.Bank

theorem r045000241 : AllLabels ⟨0,4,5⟩ ⟨0,0,0⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs000F.fits Hubs241F.fits Hubs045N.sound Hubs000F.sound Hubs241F.sound false 2 Joint.F2769.selected Joint.F2769.complete

end Seven.GateStar.Bank
