module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs144NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3182

def table : Masks.Tables := Masks.Tables.stored Hubs144N.chart Hubs003F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3538f38d5a71, 0x6a91a81349503e, 0x3558c38c7a01, 0x3508e384e63d,
   0x3518c3895873, 0x6a51b729d00602, 0x3538c3895c3d, 0x6a3288c3e5cc3d,
   0x3548f2b4e63c, 0x3518d398ec3c, 0x600e1570ec0c04, 0x6a2a83a9680401]

def area0 : Nat := 0xa68000318efb70f6bdf7f5a7e6bffff77dffff04dedeef2300000005fff4f731c2affdf7d7bfefffffe6fff2d7dffffdf

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6411a732a0e64c, 0x6a11956298ea4d, 0x6a9187cb992873, 0x63ce33a9800c04,
   0x350732b0ea05, 0x31a541cc7c06, 0x35370ab4e03c, 0x6a31b719d80c02,
   0x634e5712b07614, 0x3508c398e83d, 0x3538e3955470, 0x664e3571d00601]

def area1 : Nat := 0x46f46510081f690001b6d0a66feb6db5f79fda5b6d523d7fd0000006000073e000373fb8c8c721c78632d03e75fb95b637

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a6e15c1d8c638, 0x638e53b0e05a0d, 0x6a4e03b0ec3e1a]

def area2 : Nat := 0x4000000200000000259836804a01302da012429280000000000000184200000000000000610800000000004008000

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,4,4⟩ ⟨0,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,4,4⟩ ⟨0,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3182

namespace Seven.GateStar.Bank

theorem r144003112 : AllLabels ⟨1,4,4⟩ ⟨0,0,3⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs144N.fits Hubs003F.fits Hubs112F.fits Hubs144N.sound Hubs003F.sound Hubs112F.sound false 1 Joint.F3182.selected Joint.F3182.complete

end Seven.GateStar.Bank
