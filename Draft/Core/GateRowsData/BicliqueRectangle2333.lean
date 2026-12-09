module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs113FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2333

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs113F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x336662290420, 0x30d65190b208, 0x193405484a, 0x34e469e83010,
   0x3366630cd459, 0x29b411848210, 0x34f8a9888235, 0x30d7a3a46020,
   0x2da6b26d2a59, 0x34e873d11c4e, 0x336883205e08, 0x33a642285008]

def area0 : Nat := 0xf43f005c411e71aa6a735dff9104dce2b3abf7d004ff7b80bcc39254c491ff18a69f7ccff9104dce2b3aff79414fffb7f9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x32a80a8cd449, 0x16bacd2432, 0x34c7ab090c51, 0x27a2e94c460c,
   0x34e8ac14f441, 0x29d449845c10, 0x1a149598a4, 0x2b34a9449230,
   0x34e86accf430, 0x34c8836d266a, 0x315619643815, 0x19d3750608]

def area1 : Nat := 0x14854192d8b18e2049befb638802e6bb79d5904084bf8d5f1863238aa023ccf8a36583f0040000002483c00770582339cf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19f1909c0c, 0x18b3591647, 0x30d75af8d659, 0x33692bc8dc23,
   0x33384190c649, 0x6749e3d0a0480d]

def area2 : Nat := 0xb4310504110015044080124714500014910fc00000005345e4240004004000a0a05a480200000080000f6b4000c424000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨1,1,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨1,1,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2333

namespace Seven.GateStar.Bank

theorem r034113111 : AllLabels ⟨0,3,4⟩ ⟨1,1,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs113F.fits Hubs111F.fits Hubs034N.sound Hubs113F.sound Hubs111F.sound true 0 Joint.F2333.selected Joint.F2333.complete

end Seven.GateStar.Bank
