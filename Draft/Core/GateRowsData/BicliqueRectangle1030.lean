module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1030

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab475c872, 0x18eb987203, 0x1ab2ace439, 0x1ab4755602,
   0x18db90e401, 0x18eb915639, 0x1aa9c87204, 0x2d4622acc231,
   0x356721c40a04, 0x171b0ce424, 0x1a7391463e, 0x1ab1c87203]

def area0 : Nat := 0xd6ffffbfffffff7ffddffdfbe7bf77fdfef77fe7dbd7ffffed7fffdbfffffff7ffddfbdfbf7bf67fdfef77fe7fbd7fffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab3907200, 0x1ab464e63c]

def area1 : Nat := 0x12d0009000400000800000000000000008812d0000000000d1ad9009100c4040881651410800059540885bd5659000000d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1030

namespace Seven.GateStar.Bank

theorem r004143444 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs143F.fits Hubs444F.fits Hubs004N.sound Hubs143F.sound Hubs444F.sound true 1 Joint.F1030.selected Joint.F1030.complete

end Seven.GateStar.Bank
