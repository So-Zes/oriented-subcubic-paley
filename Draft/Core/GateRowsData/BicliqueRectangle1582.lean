module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs300FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1582

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs300F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x604dc53178b227, 0x6690c64a64c227, 0xcda22df4d1804e20, 0x694c9619b49e0d,
   0xd3a0b0275298f461, 0xcba070279a949e16, 0x65cd360a209e18, 0x622c9519b4b22c,
   0x604ea5322cf84f, 0x62ef96fa98fc27, 0x68cfe73a98c216, 0x61ac94da2c862c]

def area0 : Nat := 0x58b152c54bb62c58b1e2cdef

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66cde619fc6827, 0x69d15669a0bc16]

def area1 : Nat := 0x20008000000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1582

namespace Seven.GateStar.Bank

theorem r012300214 : AllLabels ⟨0,1,2⟩ ⟨3,0,0⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs300F.fits Hubs214F.fits Hubs012N.sound Hubs300F.sound Hubs214F.sound false 2 Joint.F1582.selected Joint.F1582.complete

end Seven.GateStar.Bank
