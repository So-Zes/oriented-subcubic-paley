module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F5

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd5236e6518900802, 0x6ab468c9d87a17, 0x696dc561d86c04, 0x6a0a9448e83606,
   0xd51a475389347c24, 0x632e2571d06c05, 0x6a54d8139590a9, 0x6a313568f86e03,
   0x634e34f1d47806, 0x6a8fc551cc7005, 0x66ae3561c47c05, 0xcea34c85f2287836]

def area0 : Nat := 0x3704fd16784aa17bf5fb13cc068842805b0a69463124c4af16f47bf1264efb1edc59f10843dd23ec5d716d84ef06bc0ae

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6571c73284ba31, 0x6726f280d86017, 0xce9fec4572849c04, 0x6a313711d47c03,
   0x6a51c85a987632, 0x67b1e3a9405c18, 0x6a4a83b1405006, 0x685006e2a9145d,
   0x68519702a87a06, 0x5fed26329c6c2e, 0x66900651e05e00, 0x63d0b5199ca224]

def area1 : Nat := 0x94bc92ef1c610934f984315edc36510477b14d410d157e10da5bc4db26da9de8314000a32c423264a0bc00340000480109

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd1a32ae1e85c0801, 0xd55faaa398b80401, 0xd3634ca56a74c022, 0x68ce2611a86e17,
   0x636ca519a4a028, 0x68ea7329346a24, 0x66af15621ca005, 0x66b1c89b0cea32,
   0x584a3379444820]

def area2 : Nat := 0xb10af02f680c806b00c22800bfb020009004200840820000139849812ca4ae82b00c6040808012d009000001ed900c410

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F5

namespace Seven.GateStar.Bank

theorem r001014145 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs145F.fits Hubs001N.sound Hubs014F.sound Hubs145F.sound true 2 Joint.F5.selected Joint.F5.complete

end Seven.GateStar.Bank
