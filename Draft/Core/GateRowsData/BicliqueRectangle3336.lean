module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3336

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs033F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x594c6519f89824, 0x6290465a6cb217, 0x68d05692c4de18, 0x662fd6bacc9a30,
   0x684ca50244b017, 0x69cf8782783417, 0x698fd3c19c820d, 0x6852389369143f,
   0x66af0599bcbc17, 0xd265cf87a27d3c13, 0xcf9d4b1459bc7e19, 0xcd628bb3f1bcc217]

def area0 : Nat := 0x251b3f0a5991c0c98a368c10b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66cb1501e87e2e, 0x66b0d6530c6228, 0x69d13619886c18, 0x67b3865a851261,
   0x6851082278ca13, 0x65700611e86210, 0x68504783293c17, 0x66b0a782ccca13,
   0xba5aeb3379782e13, 0xc1196bb48978a025, 0xcc64ade6b9f8982b]

def area1 : Nat := 0x1a8401fc0362e204892222c80

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3336

namespace Seven.GateStar.Bank

theorem r345033514 : AllLabels ⟨3,4,5⟩ ⟨0,3,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs033F.fits Hubs514F.fits Hubs345N.sound Hubs033F.sound Hubs514F.sound false 2 Joint.F3336.selected Joint.F3336.complete

end Seven.GateStar.Bank
