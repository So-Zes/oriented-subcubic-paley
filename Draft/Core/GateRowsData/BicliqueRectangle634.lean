module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs040FSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F634

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs040F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd224ed6369585400, 0x666a43412c4e00, 0x659166b9ec9c2c, 0x622de679a08402,
   0x674e43c964682e, 0xc09bc42160540e04, 0xce9929d4313c5603, 0x6911679298c808,
   0x66f026f25c9e10, 0x63b026993c5427, 0x68aed531ec962c, 0xd41f46d2c8cc2c00]

def area0 : Nat := 0x10cc0007ffc000e7fd57f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x62cf23d1a07224, 0x5e8c94e9c8aa17, 0x68af769a7d1608, 0x6a1457a9b49625,
   0x622a6361a05227, 0x65908691b4ac16, 0xc09dea54313c340a]

def area1 : Nat := 0x80c00001902aea

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F634

namespace Seven.GateStar.Bank

theorem r002040421 : AllLabels ⟨0,0,2⟩ ⟨0,4,0⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs040F.fits Hubs421F.fits Hubs002N.sound Hubs040F.sound Hubs421F.sound false 2 Joint.F634.selected Joint.F634.complete

end Seven.GateStar.Bank
