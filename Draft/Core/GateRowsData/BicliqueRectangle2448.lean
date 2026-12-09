module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs424FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2448

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs434F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x687017eb58c830, 0x5fcc85228c9c28, 0x61b016f300c80e, 0x693016b0c85015,
   0x675167ea7d1c32, 0x672dd4da00b825, 0x66f368b3ad3a64, 0x69f0f60190a435,
   0x686dd4ea1ca232, 0x690c85e9ac6023, 0x690ff6b0cc5420, 0x691016b21c6419]

def area0 : Nat := 0x8228482212c4b902181b7e67cdc516f659fb2e8df7727cd97862d555060b7bb163d1df032157dd7ad5da97ad1d492a9719

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x61ea3331449c23, 0x69146529ac6418, 0x68cfa6b27d0c2a, 0x602f232138461c,
   0xd25a896361acc44e, 0xc35ac64290b45209, 0x68d3a8bb213a47, 0x602dd438cc641d,
   0x69f0d80b798064, 0x690a5491acb81a, 0x664ef6e990801f, 0x618f24f9f8a832]

def area1 : Nat := 0x94374ef12d25bd08e40000a4a0ea1cc02b30c241c40e7a619910f0c612544000002dec948e9da96ce473653e58e97be403

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcfe02d65f2005025, 0x5bca4359445023, 0x69d4887a2c6407, 0x689166b3210e5c,
   0x65917519acbe15, 0x66cff6ea00b829, 0x68701763590e2d, 0x67b3a8b3213a25,
   0x68eff791686417, 0x675164e990b030, 0x675236eac46428, 0x690c84ea1cba1a]

def area2 : Nat := 0x18505034ff16ca5bc12d856016f80b000204a44358485842412870b8c290000000000143031a545224a1d0d70089b9

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xb3d487a270a43408]

def area3 : Nat := 0xaf80000000000000000000000000080000082020800000000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2448

namespace Seven.GateStar.Bank

theorem r034434424 : AllLabels ⟨0,3,4⟩ ⟨4,3,4⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs434F.fits Hubs424F.fits Hubs034N.sound Hubs434F.sound Hubs424F.sound true 2 Joint.F2448.selected Joint.F2448.complete

end Seven.GateStar.Bank
