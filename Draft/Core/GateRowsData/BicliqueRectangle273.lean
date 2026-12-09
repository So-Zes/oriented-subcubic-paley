module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F273

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a33f54630, 0x31c4b1843005, 0x34880b58d626, 0x33a43980a21a,
   0x34f85b21806e, 0x2e26526cc430, 0x2fd3a9bcc218, 0x346389906428,
   0x3547eab94679, 0x2e36ba8d1430, 0x315522144606, 0x33a7eb1cce51]

def area0 : Nat := 0xde7fd07fcaff3fbf6e7fbfebe509d6e6fbfbf24fafde7ce29fe7f78ffeaffbfbd27fcffebe401f62efbfff3cfafde6efad

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34676274c45b, 0x2e937190a618, 0x336801344618, 0x2e2642746a28,
   0x3157eaa54e64, 0x2dd451a86002, 0x3466a274ce37]

def area1 : Nat := 0xb989bee6b08fe3af8b74502088e2f90eca390096400001beec205293be6cc03ae28398160339bb66c0002a280000601283

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F273

namespace Seven.GateStar.Bank

theorem r001131144 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs131F.fits Hubs144F.fits Hubs001N.sound Hubs131F.sound Hubs144F.sound true 2 Joint.F273.selected Joint.F273.complete

end Seven.GateStar.Bank
