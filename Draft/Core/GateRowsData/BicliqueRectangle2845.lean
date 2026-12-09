module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs055NSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2845

def table : Masks.Tables := Masks.Tables.stored Hubs055N.chart Hubs003F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2e3561d8783b, 0x1a91c47c21, 0x31a719c0700a, 0x2e0561c07c14,
   0x351701d47021, 0x3528e2b4dc3c, 0x1a946ce238, 0x351729d8e23e,
   0x31c609d87021, 0x171aa4ea3e, 0x1aa46cec38, 0x171aa4782c]

def area0 : Nat := 0x79f7e3d73f7a3ffbddbf3e8ffffdfefdfbdfefffffffffffffdedf7ffee9f7ffffdbfffeffffbfffffffef

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5c47e3a8ec2813, 0x18e388ea0a, 0x18e3895c70, 0x354a6c647013]

def area1 : Nat := 0x7c8903398ffff402c78146ed080c003403cd0902226091a3434b992f244b9024e075984384a051d0602ed1

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,5,5⟩ ⟨0,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,5,5⟩ ⟨0,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2845

namespace Seven.GateStar.Bank

theorem r055003111 : AllLabels ⟨0,5,5⟩ ⟨0,0,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs055N.fits Hubs003F.fits Hubs111F.fits Hubs055N.sound Hubs003F.sound Hubs111F.sound false 1 Joint.F2845.selected Joint.F2845.complete

end Seven.GateStar.Bank
