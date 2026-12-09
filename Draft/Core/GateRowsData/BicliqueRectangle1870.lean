module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs404FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1870

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a9470e23e, 0x1aac6dc4ae, 0x1aa380ea3e, 0x31c712443c0a,
   0x319551c03e16, 0x354702a8580d, 0x352389304216, 0x171aa47814,
   0x1aa46cec38, 0x171aa8e03e, 0x33192aecee71, 0x18cb955c70]

def area0 : Nat := 0xfefdfcf7fbf7bf7fffbff7ff9fcf7ffffff56fffdf7efbdbffefdfcf7fbf7bf7ffffff7ffdfef7ffffff5efffdf7fffdbf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x345761c47031, 0x18e3895275]

def area1 : Nat := 0x8000000000000000024a582760439296097880408480240028000000000000000024a58272043929609680040848020002

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1870

namespace Seven.GateStar.Bank

theorem r013404111 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs111F.fits Hubs013N.sound Hubs404F.sound Hubs111F.sound true 2 Joint.F1870.selected Joint.F1870.complete

end Seven.GateStar.Bank
