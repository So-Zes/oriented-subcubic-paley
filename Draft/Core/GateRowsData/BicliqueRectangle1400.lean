module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs105FSound
public import Draft.Core.GateRowsData.Hubs403FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1400

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs403F.chart Hubs105F.chart
abbrev Covered := Masks.Cover ⟨28,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19cb8158aa, 0x1aa461c438, 0x1a92a8e23b, 0x18e465ca70,
   0xc715a73, 0x1a0c6de43d, 0x1541c40a03, 0x18d3895c71,
   0x1aab98e247, 0x1642a8e23b, 0x187b807801, 0x1a9478e01c]

def area0 : Nat := 0xdffe50bdf7f58fd6f75afd7fc79b963f18fdfff5bf1a6f1cf1eec5bf57fd3db4f7c7bf57fc7bf163d1cf4ffc5bf14ac52b

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1aac71cc15, 0xc65ca06, 0xb8cea3a, 0x1a8c69e43e,
   0x18d38cea70, 0x1a9be8e002]

def area1 : Nat := 0x4204b41bd05bc16d800019c008602105b419404301d604b419400841fd87f41b500841b5800000005b61b500001b58084

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨4,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨4,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1400

namespace Seven.GateStar.Bank

theorem r011403105 : AllLabels ⟨0,1,1⟩ ⟨4,0,3⟩ ⟨1,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs403F.fits Hubs105F.fits Hubs011N.sound Hubs403F.sound Hubs105F.sound true 0 Joint.F1400.selected Joint.F1400.complete

end Seven.GateStar.Bank
