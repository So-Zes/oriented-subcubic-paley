module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1735

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs134F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a74549210, 0x2b3450e06028, 0x35474a4cdc6a, 0x19b38d523c,
   0x3057a394b218, 0x186a6d2420, 0x32e6e1c05018, 0x18e3895075,
   0x1a9454e23e, 0x18cb0c7005, 0x197471c475, 0x2b33d1647630]

def area0 : Nat := 0x9ff77fb5b6d79feefe5c7c3f9fff926ffbfc7fedb35f3f5ff97f49b21ff47afa6bee9b9dbcdbf9ffc7effbfc9fa96f75fe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x305732a0b22e, 0x1aac6da8ae, 0x31972b80ea38, 0x1a72a8e003,
   0x19f495763c, 0x2e37126d142e, 0x19b3b18608, 0x18e388ea18,
   0x33e82accb230, 0x35486a4c4010, 0x3268cb55a84a, 0x32e86acc6017]

def area1 : Nat := 0xb7df8a9767fce5b292cef16f45b437be10db497dfdf7f796b0ff873b0eec1623eb07fa52245b502491e534917fb07f83be

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34692c35dca9]

def area2 : Nat := 0x211000020808002180840000000000000002100000219

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1735

namespace Seven.GateStar.Bank

theorem r013134111 : AllLabels ⟨0,1,3⟩ ⟨1,3,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs134F.fits Hubs111F.fits Hubs013N.sound Hubs134F.sound Hubs111F.sound true 2 Joint.F1735.selected Joint.F1735.complete

end Seven.GateStar.Bank
