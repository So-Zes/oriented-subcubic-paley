module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3326

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs033F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x67d156a2ecd22f, 0x685047a26c8226, 0x657145ba84922e, 0xce628ea491344408,
   0x67300622cc9230, 0x67cf0662088230, 0x66d255d9a89a1b, 0x64d00762fd044c,
   0x66abb52a189a1b, 0x69914510dc4a20, 0xd197ea1248c43008, 0xc55d86f28124200d]

def area0 : Nat := 0x4caf6a45d93e2cd8922acd83

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66cfc6ba08b21b, 0x69d0063b0cf410, 0x67d256926ca226, 0x67d126a1a4b220,
   0x64cec5018c8218, 0x684d2501488226, 0x65d2b92b10b210, 0xd1a4d0051164981b]

def area1 : Nat := 0x1941008b0c2000000756ba0c8

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3326

namespace Seven.GateStar.Bank

theorem r345033214 : AllLabels ⟨3,4,5⟩ ⟨0,3,3⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs033F.fits Hubs214F.fits Hubs345N.sound Hubs033F.sound Hubs214F.sound false 2 Joint.F3326.selected Joint.F3326.complete

end Seven.GateStar.Bank
