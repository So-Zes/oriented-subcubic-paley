module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1021

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab475c4ab, 0x1aab915606, 0x18cb90e606, 0x1ab318ea39,
   0x1ab46dc8a9, 0x1ab394e203, 0x18e38ce439, 0x1ab4755671,
   0x1ab46c7205, 0x19b475c89b, 0x1ab390e438, 0x18eb90e039]

def area0 : Nat := 0xfffd7ff5b7ffff7effffffffc4b95df496afffcffbfffffff7ff77ff5bfffff7fffffffffe4bb5ffc96afffcf79fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1021

namespace Seven.GateStar.Bank

theorem r004143111 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs143F.fits Hubs111F.fits Hubs004N.sound Hubs143F.sound Hubs111F.sound true 0 Joint.F1021.selected Joint.F1021.complete

end Seven.GateStar.Bank
