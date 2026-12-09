module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs454FSound
public import Draft.Core.GateRowsData.Hubs503FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2518

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs503F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5fcde52224ba4e, 0x66f336e9384a0d, 0x6872b7f3e94815, 0x2c8521e49c23,
   0x690da52a24d65e, 0x6910875a00d632, 0x6751336160642c, 0x6850f6c3011264,
   0x6870864274cc29, 0x348791ac6415, 0x348863c94832, 0x33a80b75642c]

def area0 : Nat := 0x5dfd53a10b1e2ef8f8c3568f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x687016d359165d, 0x6872c80a953223, 0x6590f79138461c, 0x66af064274a416,
   0x674fe62ac8641a, 0x6671652990662d]

def area1 : Nat := 0x842c7c8022000017acc111

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨5,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨5,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2518

namespace Seven.GateStar.Bank

theorem r034503454 : AllLabels ⟨0,3,4⟩ ⟨5,0,3⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs503F.fits Hubs454F.fits Hubs034N.sound Hubs503F.sound Hubs454F.sound true 0 Joint.F2518.selected Joint.F2518.complete

end Seven.GateStar.Bank
