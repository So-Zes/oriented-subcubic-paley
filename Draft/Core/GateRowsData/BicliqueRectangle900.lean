module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs411FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F900

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x355722b8e43b, 0x3528eb907c01, 0x3398d390ec39, 0x3548eaa0e406,
   0x3418db955610, 0x18ea4d2451, 0x31c559d47202, 0x192b914608,
   0x3368eaad0464, 0x31e71acce449, 0x34f56a381005, 0x2e2561d47200]

def area0 : Nat := 0xd76f7cbff2ffcbff2f7fbff6ffcbb6af7c9d6a75997f4f78bffaff8bff2ffebff2ffebff3ff89bf2f7cbde2f58f9e3efab

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x325410ec0a03, 0x31d702ace806, 0x33e8ebacea02, 0x325642a48205]

def area1 : Nat := 0x2000306ac39242490890c0002202a4312422018906fd240002801a866e1938622091862801b86000000000000002c00000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F900

namespace Seven.GateStar.Bank

theorem r004011411 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨4,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs411F.fits Hubs004N.sound Hubs011F.sound Hubs411F.sound true 2 Joint.F900.selected Joint.F900.complete

end Seven.GateStar.Bank
