module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs511FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3358

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs303F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd0a12bc479101a09, 0xcbe12ef579f4a848, 0x1a248da4862692c2a0b, 0x1803bd8ec05799c7e26,
   0xcc244d15092c3e1d, 0xd124ea03d9086e24, 0x1a249e00b6502348a2f, 0xc25b4692b1345e1d,
   0xc51dca0349609612, 0xc01a4bc4092c841c, 0xd3612f763ac91a1e, 0xcf24314741f48809]

def area0 : Nat := 0x18a76bc78f146c5ad16ec48b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18036d6e8f34934540f, 0x652ed4c1ec8809, 0xbed9cbf2587c1e0c, 0x1a045212bc4317c5e09]

def area1 : Nat := 0x2485000000082000020001180

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3358

namespace Seven.GateStar.Bank

theorem r345303511 : AllLabels ⟨3,4,5⟩ ⟨3,0,3⟩ ⟨5,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs303F.fits Hubs511F.fits Hubs345N.sound Hubs303F.sound Hubs511F.sound false 2 Joint.F3358.selected Joint.F3358.complete

end Seven.GateStar.Bank
