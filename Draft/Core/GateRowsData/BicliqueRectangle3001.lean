module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs335FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3001

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs335F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x682d667a58e44e, 0x65924721ac9c40, 0x666dd51a1ce65c, 0x6ad488ea58d640,
   0x610dd591707200, 0x69f086019c6e15, 0x69edd591c8c22a, 0x675248c3853a35,
   0xc3dba99390e4540e, 0xce624c64ea349435, 0xd3644d54a9f8dc15, 0x667146e9704600]

def area0 : Nat := 0x150a0225583d004d0a8c0c02f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x610a0439702a00, 0x675165caa0c63a, 0x6a1418b3193a74, 0x6590d80b497280,
   0x672dd439701401, 0x66f0f72188aa2a, 0x62ec4601e47223, 0x666dd49a0cb823,
   0x6a1016b24d0049, 0x692dc6ba58d64e, 0x69d42843758033, 0xcea28e94e234c635]

def area1 : Nat := 0x81180800802080850000f81

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xce22ce963280c64a, 0xcb232d64ea44ca4d, 0xd3d8e9f391545400, 0xcc9be72331703e04,
   0xd0a32a44e9acc45f, 0xd4202d658a18b231]

def area2 : Nat := 0x40000004200001230001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,3,5⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,3,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3001

namespace Seven.GateStar.Bank

theorem r133335424 : AllLabels ⟨1,3,3⟩ ⟨3,3,5⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs335F.fits Hubs424F.fits Hubs133N.sound Hubs335F.sound Hubs424F.sound true 2 Joint.F3001.selected Joint.F3001.complete

end Seven.GateStar.Bank
