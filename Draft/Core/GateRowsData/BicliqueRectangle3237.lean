module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3237

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd21e487310540e01, 0xcce1ee5602087632, 0x6910175a905400, 0x667205c990c246,
   0x68308642e1188a, 0xd15ccdd39190b801, 0x6ad48843210e47, 0x67f2473b716432,
   0x666c855a910e15, 0x6910f470c80e00, 0x690dd5321c5403, 0x65cdd439707a0a]

def area0 : Nat := 0xf3ec0005df7fbe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69141843210e15, 0x602e859a90f22a, 0x69f01792042a01, 0x610c8439702a07,
   0x69f2164299022b, 0x6910f75a20c032, 0x6912a9239d5632, 0xd3e10cc601d8c83b,
   0xd21e6a4318541800]

def area1 : Nat := 0x1c90000a22cac9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3237

namespace Seven.GateStar.Bank

theorem r233334424 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs334F.fits Hubs424F.fits Hubs233N.sound Hubs334F.sound Hubs424F.sound false 0 Joint.F3237.selected Joint.F3237.complete

end Seven.GateStar.Bank
