module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs130FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F732

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs130F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc59906b2d1545412, 0x689014399c862a, 0x690f66db34b42f, 0x602f13e0f06414,
   0x6510075a885821, 0x654f152218fe1b, 0x602953e17c8626, 0xd123901631342803,
   0x59aa2321285e21, 0x6ab11692510e3e, 0x5fcf9749f0b414, 0x660e7539f06a2c]

def area0 : Nat := 0x610a008000efbc0003ff3f5e

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5e2a438990b421, 0x6891c773b4f814, 0x6511a80bc48c14, 0x6751978a54ea37,
   0x5f2e3539f0ce3e, 0xc21f29c429fc5207, 0xc01f4e7551704204, 0xca23901789dc2804,
   0xcb12e7f2f8a42e0a]

def area1 : Nat := 0x5940000c02c9e1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F732

namespace Seven.GateStar.Bank

theorem r002130124 : AllLabels ⟨0,0,2⟩ ⟨1,3,0⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs130F.fits Hubs124F.fits Hubs002N.sound Hubs130F.sound Hubs124F.sound false 2 Joint.F732.selected Joint.F732.complete

end Seven.GateStar.Bank
