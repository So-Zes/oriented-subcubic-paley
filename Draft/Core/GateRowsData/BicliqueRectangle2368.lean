module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2368

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs344F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x67501762510019, 0x59a973d14c3208, 0x602f16b2306610, 0x67eec5c2486408,
   0x664c861a1cf45e, 0x6973d7b3c48628, 0x651208b2750459, 0x67f3a8b3d12841,
   0x62ecd52a30a415, 0x65d206ea1ca430, 0x69ef4529f0641c, 0x6650e82ad4f433]

def area0 : Nat := 0x164851116e600386ac411121c1ba07b80020420503024c183020a10886281000208630140000016c858212aa51882282aa

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x64d016b30d1825, 0x690e74d918220c, 0xd1a0c942c8cc4a09, 0x6511667a90922b,
   0x690d6661ac8c1c, 0x5d2d53f9b0b419, 0x651165f22c9210, 0xcca46c85aa1c5c10,
   0x61abb46188a210, 0x690ff6424cb410, 0x691114d9908c18, 0x69f016ab00fe33]

def area1 : Nat := 0x80260860002529000008a000010100021a50000086002208d040400e10005bb000c10c422c042022d08f043418e16a414b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x66d01461184411, 0x67ef443970a412, 0x664ff6b2c51661, 0xc81f2c64fa485c20,
   0x6870f78990b207, 0x690c53e1ac8c08, 0x5eacd5e9f08622, 0x68f0e66b21862a,
   0x6910f62b00dc43, 0x67f05662f90e83, 0xd394a973f9183210, 0xcca40f96b21cb812]

def area2 : Nat := 0x1000400108040006a040015a449812445280000400b0a8db10000000b4aa00a0006df910404308028001108097f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd3a3ec1519908c22, 0x690f94ea488025, 0x66d287eb712459, 0x62af97628cf461,
   0x6470e4a9fcb418, 0x66d01642691830, 0x69d206e9acc216, 0x674f96f1ac9c29,
   0x664f974b58c22d, 0x66506642d46417]

def area3 : Nat := 0x11440092509094008812400008420490094018812475cc0d90000000001400000004850000000000000002100000114485

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2368

namespace Seven.GateStar.Bank

theorem r034344241 : AllLabels ⟨0,3,4⟩ ⟨3,4,4⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs344F.fits Hubs241F.fits Hubs034N.sound Hubs344F.sound Hubs241F.sound true 2 Joint.F2368.selected Joint.F2368.complete

end Seven.GateStar.Bank
