module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs052FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F531

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs440F.chart Hubs052F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5f6a63d0802004, 0x348798542004, 0x2fa491cc5008, 0x34f90acd5a9d,
   0x32d411d8b659, 0x329763985a10, 0x32d7a258f220, 0x333579948e41,
   0x32e92a60f440, 0x3012b8a84001, 0x32990b3d7059, 0x31879a8cfa08]

def area0 : Nat := 0x28ad3fde838f7b0441adfd3bd354388811c75fd2edfde9f7be00400063c8d7e3bfb1ed715c0e032c8415efbf90ff7ff9cf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x329883c9d880, 0x30372b30f464, 0x34a90a58dc20, 0x2fa3e9741c08,
   0x32d79bacf441, 0x33e7db3d6659, 0x32e4c248dc20, 0x5d8e566268921e,
   0x66b2589c387620, 0x69f245ca793a02, 0x32d843b12420, 0x5ca963e9e0200e]

def area1 : Nat := 0xeeff009000b89e0a425bea3de243a2ca298ce7edecaaef82d000102e00213d7b8f4e7a8de904408c335d38a11678849639

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3037a208ae47, 0x2cc57a38fa59, 0x32567aec9240, 0x32d7a3b0a041,
   0x653022c8401002, 0x63cd7248b44420, 0x602732a8b85407]

def area2 : Nat := 0x23080e40000c9600100000ffc0c100043f902101ad0b3888306c0000b08e4410040000222c840b08c4100240094b2ce401

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F531

namespace Seven.GateStar.Bank

theorem r001440052 : AllLabels ⟨0,0,1⟩ ⟨4,4,0⟩ ⟨0,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs440F.fits Hubs052F.fits Hubs001N.sound Hubs440F.sound Hubs052F.sound true 0 Joint.F531.selected Joint.F531.complete

end Seven.GateStar.Bank
