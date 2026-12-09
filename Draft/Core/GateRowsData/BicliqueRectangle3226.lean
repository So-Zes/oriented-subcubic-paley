module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs115FSound
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3226

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a6e53b0f40200, 0x6a31b72b91583b, 0x6a71e723800400, 0x6a31a571d87639,
   0x6ab1a72ab0ec72, 0x6a71e729881c02, 0x6a953729c89401, 0x6a31a6e2c95876,
   0x65ae056a1ce601, 0x660e656a40e601, 0x65ae6722b4e401, 0x6a8e03b0e40600]

def area0 : Nat := 0xebfc000ddfffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a70273b942802, 0x6a70272ae82802, 0x6a90c701d83401, 0x634e43a9887617]

def area1 : Nat := 0x14340002318000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3226

namespace Seven.GateStar.Bank

theorem r233334115 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs334F.fits Hubs115F.fits Hubs233N.sound Hubs334F.sound Hubs115F.sound false 0 Joint.F3226.selected Joint.F3226.complete

end Seven.GateStar.Bank
