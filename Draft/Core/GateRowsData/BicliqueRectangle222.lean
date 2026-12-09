module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F222

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs113F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x35471a28e23e, 0x354711c43006, 0x1a33f54606, 0x3468dbf55455,
   0x319710f06005, 0x355a3465e4a3, 0x3527d3705006, 0x31971370ea3e,
   0x31c4b1843005, 0x31c71ab8ea62, 0x3547eab94679, 0x31c752a8ea37]

def area0 : Nat := 0xde3fef7ffbfdffff6fffffffffce54a5f7dffefffffffffffff3fef7ffbfdffff6fffffffffde54a5f7dffefffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2e24ea286c30, 0x3338a9847003, 0x346869a8ca37]

def area1 : Nat := 0xc03310c2000e2008235ac92100088430420c0335ac000000002118c40000600082210892100088430240021000000010c4

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F222

namespace Seven.GateStar.Bank

theorem r001113144 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs113F.fits Hubs144F.fits Hubs001N.sound Hubs113F.sound Hubs144F.sound true 0 Joint.F222.selected Joint.F222.complete

end Seven.GateStar.Bank
