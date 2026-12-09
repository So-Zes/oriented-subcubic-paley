module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs250FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2482

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs250F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x674f86e2388e40, 0x690fd791e03807, 0x30875a38a216, 0x69d4678b712c91,
   0x62acf4c9906028, 0x5f4c351a28f84c, 0x66d26639b8aa54, 0x33375a511c5e,
   0x5fad665a8d181c, 0x66d287c2006018, 0x68f3691b70fc07, 0x33189bacf037]

def area0 : Nat := 0xfd000044339ee0001655fcfc579e7b9b1d7ff77d77f7dfff33c812804a32df00016ffbda47ec1feb9f77fedb7fbffdffd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2f86e1fcb00e, 0x32c7eba9045b, 0x62acf63a64f010, 0x333873211c1f,
   0x69d156aa64f479, 0x34775b0cf010, 0x34e7fbc08e20, 0x3387c200b230,
   0x2f959270f040, 0x301792dcce0e, 0x2f16ca592245, 0x323752286e07]

def area1 : Nat := 0xc0580d505987b70a4b3bf81487d20a8a212ce7b00f85d85b7993d1080002f76000297f4d7dd79bdd4d6f9936f5fdcbe003

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x31267a64f428, 0x32b803714e8e, 0x671236da710640, 0x5e4a337154a23f]

def area2 : Nat := 0x886000000000000001a3d4350002e8900940029add0002a1a0000000000000000000000318000100400000000861398000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2482

namespace Seven.GateStar.Bank

theorem r034443250 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨2,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs250F.fits Hubs034N.sound Hubs443F.sound Hubs250F.sound true 0 Joint.F2482.selected Joint.F2482.complete

end Seven.GateStar.Bank
