module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2789

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs303F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd31e6a0421203c11, 0x6771379ba0800b, 0x6612c84a60ee26, 0x652ed4c1ac881d,
   0xc9df6f8511f4a00b, 0xd21f8d1611e0240e, 0xcee26ef5b2c09a0b, 0xc51d0c23e908260f,
   0xd0a20a4409601207, 0xc41a4b4268c8540b, 0x6612181a61121c, 0x5eed0652c8fa12]

def area0 : Nat := 0x252b7e7d7db2e2c09b16acd9b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcb608ed75a78ca2a, 0xd3202f0509103a1c, 0xbedd0d23b9401e09, 0xcf242ed421402411]

def area1 : Nat := 0x28801a0000018005880008000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2789

namespace Seven.GateStar.Bank

theorem r045303544 : AllLabels ⟨0,4,5⟩ ⟨3,0,3⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs303F.fits Hubs544F.fits Hubs045N.sound Hubs303F.sound Hubs544F.sound false 2 Joint.F2789.selected Joint.F2789.complete

end Seven.GateStar.Bank
