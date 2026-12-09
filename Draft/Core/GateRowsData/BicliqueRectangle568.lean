module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F568

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a919551c47c21, 0x6a550731c07805, 0x6a91c701f07c03, 0xca5cec6571f88622,
   0x6a91e8cab47c03, 0x6a71956aa8ea06, 0x6a31e742a88621, 0xc0d9aa93a9280c04,
   0x6a4e671ab87004, 0x6a32854a40a822, 0x638e7569dc7c11, 0x6511874aa50606]

def area0 : Nat := 0x3480000fffc000fffbf97

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x634e6561c47a03, 0x6a2e2561cc7a06, 0x6a31a731cc7805, 0xd4e38f072918280b]

def area1 : Nat := 0x9207f68

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F568

namespace Seven.GateStar.Bank

theorem r002013412 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs013F.fits Hubs412F.fits Hubs002N.sound Hubs013F.sound Hubs412F.sound false 2 Joint.F568.selected Joint.F568.complete

end Seven.GateStar.Bank
